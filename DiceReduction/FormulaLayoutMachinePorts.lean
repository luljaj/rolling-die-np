import DiceReduction.FormulaLayoutMachineWords

namespace DiceReduction.FormulaLayoutBit.Machine
open Word Query Encoding Plesnik Plesnik.Layout

def hubs (src : Word n) := entry src (num 0)
def clauses (src : Word n) := entry src (num 1)
def relays (src : Word n) := entry src (num 2)
def variables (src : Word n) := entry src (num 3)
def topW (src k : Word n) := hubField src k 0
def crossW (src k : Word n) := hubField src k 1

def crossing : SlotGraph.Patch Nat → Bool
  | .single _ => false
  | .crossing _ _ => true

theorem val_topW (src k : Word n) (v : Args n) (hs : List HubRecord)
    (hv : src.eval v=packList (Machine.fields m r count hs)) (hk : val k v<hs.length) :
    val (topW src k) v=hs[val k v].top.toNat := by
  rw [topW,val_hubField _ _ _ _ _ hv hk (by decide)]
  rcases hs[val k v] with ⟨t,op⟩; cases op <;> rfl

theorem val_crossW (src k : Word n) (v : Args n) (hs : List HubRecord)
    (hv : src.eval v=packList (Machine.fields m r count hs)) (hk : val k v<hs.length) :
    val (crossW src k) v=(crossing hs[val k v].op).toNat := by
  rw [crossW,val_hubField _ _ _ _ _ hv hk (by decide)]
  rcases hs[val k v] with ⟨t,op⟩; cases op <;> rfl

/-- Look up the base vertex of a disk slot in the physical boundary order. -/
def slotW (src k : Word n) : Nat → Word n
  | 0 => hubField src k 2
  | 1 => (crossW src k).test (num 0) (hubField src k 4) (hubField src k 8)
  | 2 => (crossW src k).test (num 0) (num 0) (hubField src k 4)
  | 3 => (crossW src k).test (num 0) (num 0) (hubField src k 6)
  | _ => num 0

theorem val_slotW (src k : Word n) (p : Nat) (v : Args n) (hs : List HubRecord)
    (hv : src.eval v=packList (Machine.fields m r count hs)) (hk : val k v<hs.length) :
    val (slotW src k p) v=(((opSlots hs[val k v].op)[p]?).getD (0,false)).1 := by
  have field (q : Nat) (hq : q<10) := val_hubField src k q v hs hv hk hq
  have cross := val_crossW src k v hs hv hk
  generalize eq : hs[val k v]=h at field cross ⊢
  rcases h with ⟨t,op⟩
  match p with
  | 0 | 1 | 2 | 3 =>
    cases op <;> simp [slotW,val_test,val_num,field,cross,hubFields,crossing,opSlots]
  | p+4 => cases op <;> simp [slotW,val_num,opSlots]

private def matchField (src k v : Word n) (q : Nat) := (hubField src k q).test v (num 1) (num 0)

private def portTally (src k v : Word n) :=
  ((matchField src k v 2).app (matchField src k v 4)).app
    ((crossW src k).test (num 0) (num 0) ((matchField src k v 6).app (matchField src k v 8)))

private theorem val_portTally (src k dest : Word n) (v : Args n) (hs : List HubRecord)
    (hv : src.eval v=packList (Machine.fields m r count hs)) (hk : val k v<hs.length) :
    val (portTally src k dest) v=((opSlots hs[val k v].op).filter (fun t => t.1==val dest v)).length := by
  have field (q : Nat) (hq : q<10) := val_hubField src k q v hs hv hk hq
  have cross := val_crossW src k v hs hv hk
  generalize eq : hs[val k v]=h at field cross ⊢
  rcases h with ⟨t,op⟩
  cases op with
  | single p =>
    rcases p with ⟨a,b⟩
    by_cases ha : a.1=val dest v <;> by_cases hb : b.1=val dest v <;>
      simp [portTally,matchField,field,cross,crossing,hubFields,opSlots,ha,hb]
  | crossing p q =>
    rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩
    by_cases ha : a.1=val dest v <;> by_cases hb : b.1=val dest v <;>
      by_cases hc : c.1=val dest v <;> by_cases hd : d.1=val dest v <;>
      simp [portTally,matchField,field,cross,crossing,hubFields,opSlots,ha,hb,hc,hd]

/-- Bounded iteration over every hub. The body receives the unary hub ordinal. -/
def forHubs (src : Word n) (body : Word (n+1)) := range (hubs src) body

theorem rangeZip (xs : List A) (j : Nat) (f : Nat → Bits) (g : A → Nat → Bits)
    (h : ∀ i (hi : i<xs.length), f (j+i)=g xs[i] (j+i)) :
    (List.range' j xs.length).flatMap f=(xs.zipIdx j).flatMap fun (x,i) => g x i := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.range'_succ,List.zipIdx_cons,List.flatMap_cons]
    rw [show f j=g x j by simpa using h 0 (by simp)]
    congr 1
    apply ih
    intro i hi
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (i+1) (by simpa using hi)

theorem eval_forHubs (src : Word n) (body : Word (n+1)) (v : Args n) (hs : List HubRecord)
    (hv : src.eval v=packList (Machine.fields m r count hs)) (f : HubRecord → Nat → Bits)
    (hf : ∀ k (hk : k<hs.length), body.eval (cons (ones k) v)=f hs[k] k) :
    (forHubs src body).eval v=hs.zipIdx.flatMap (fun (h,k) => f h k) := by
  have hc := val_header src v hs hv 0
  change ((hubs src).eval v).length=hs.length at hc
  rw [forHubs,eval_range,hc,List.range_eq_range']
  exact rangeZip hs 0 _ f (by simpa using hf)

/-- Count all ports at one base vertex on one side, skipping the first
`start` hubs. The zero start gives the count for the whole side. -/
def sideCountW (src start side dest : Word n) :=
  forHubs src (ltCase z start.wk (num 0)
    ((topW src.wk z).test side.wk (portTally src.wk z dest.wk) (num 0)))

private theorem countZip (hs : List HubRecord) (j s : Nat) (side : Bool) (dest : Nat) :
    ((hs.zipIdx j).map (fun (h,k) => if k<s then 0 else if h.top=side then
      ((opSlots h.op).filter (fun t => t.1==dest)).length else 0)).sum =
      sideCount (hs.drop (s-j)) side dest := by
  induction hs generalizing j with
  | nil => simp [sideCount]
  | cons h hs ih =>
    simp only [List.zipIdx_cons,List.map_cons,List.sum_cons,ih]
    by_cases lt : j<s
    · simp [lt,show s-j=(s-(j+1))+1 by omega]
    · have a : s-j=0 := by omega
      have b : s-(j+1)=0 := by omega
      by_cases hs' : h.top=side <;> simp [lt,a,b,hs',sideCount]

theorem val_sideCountW (src start side dest : Word n) (v : Args n) (hs : List HubRecord)
    (hv : src.eval v=packList (Machine.fields m r count hs)) (b : Bool) (hb : val side v=b.toNat) :
    val (sideCountW src start side dest) v=sideCount (hs.drop (val start v)) b (val dest v) := by
  let body := ltCase z start.wk (num 0) ((topW src.wk z).test side.wk (portTally src.wk z dest.wk) (num 0))
  change ((forHubs src body).eval v).length=_
  rw [eval_forHubs _ _ _ _ hv (fun _ k => body.eval (cons (ones k) v)) (by simp)]
  simp only [List.length_flatMap]
  rw [← Nat.sub_zero (val start v),← countZip hs 0 (val start v) b (val dest v)]
  congr 1
  apply List.map_congr_left
  intro ⟨h,k⟩ hit
  have hk : k<hs.length := by
    have := List.mem_zipIdx hit
    omega
  have he : hs[k]=h := by
    have := List.mem_zipIdx hit
    simpa using this.2.2.symm
  have hv' : src.wk.eval (cons (ones k) v)=packList (Machine.fields m r count hs) := by simpa using hv
  have tk := val_topW src.wk z (cons (ones k) v) hs hv' (by simpa using hk)
  have ck := val_portTally src.wk z dest.wk (cons (ones k) v) hs hv' (by simpa using hk)
  simp only [val_z,val_wk,he] at tk ck
  change val body _=_
  simp only [body,val_ltCase,val_z,val_wk,val_num,val_test,tk,ck,hb]
  cases ht : h.top <;> cases b <;> simp

end DiceReduction.FormulaLayoutBit.Machine