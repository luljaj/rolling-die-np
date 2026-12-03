import Std

/-! The proxy reduction on an already cut directed source. Number its vertices
0 through n, with 0 the source and n the sink. A choice f maps each nonsink
index to a nonsource index. The corresponding actual arc is i → f(i)+1.
No assumption on planarity, degree or injectivity of the choices is needed.
-/

namespace DiceReduction.Graph

abbrev Main (n : Nat) := Fin (n+1)
abbrev Choice (n : Nat) := Fin n → Fin n

inductive Vertex (n : Nat) where
  | main (v : Main n)
  | proxy (target : Fin n)
deriving DecidableEq, Repr

/-- The four constructors give both orientations of the two undirected
edges associated to the chosen arc at each tail. -/
inductive Adj {n} (f : Choice n) : Vertex n → Vertex n → Prop where
  | forward (i) : Adj f (.main i.castSucc) (.main (f i).succ)
  | backward (i) : Adj f (.main (f i).succ) (.main i.castSucc)
  | leafward (i) : Adj f (.main i.castSucc) (.proxy (f i))
  | leafback (i) : Adj f (.proxy (f i)) (.main i.castSucc)

inductive Reach {n} (f : Choice n) : Vertex n → Prop where
  | root : Reach f (.main 0)
  | step : Reach f x → Adj f x y → Reach f y

/-- Finite multigraph tree criterion: connected and one more vertex than
edge. Here we enumerate all actual vertices and all edge occurrences. -/
def vertices (n : Nat) : List (Vertex n) :=
  (List.finRange (n+1)).map Vertex.main ++ (List.finRange n).map Vertex.proxy

inductive Edge (n : Nat) where
  | toMain (tail : Fin n)
  | toProxy (tail : Fin n)
deriving DecidableEq

def edges (n : Nat) : List (Edge n) :=
  (List.finRange n).map Edge.toMain ++ (List.finRange n).map Edge.toProxy

def Tree {n} (f : Choice n) : Prop :=
  (∀ v, Reach f v) ∧ (edges n).length + 1 = (vertices n).length

theorem edge_count (n) : (edges n).length + 1 = (vertices n).length := by
  simp [edges, vertices]; omega

/-- A directed path prefix; l holds the previously visited vertices, newest first. -/
inductive Trace {n} (f : Choice n) : List (Main n) → Main n → Prop where
  | start : Trace f [] 0
  | next (i : Fin n) : Trace f l i.castSucc → Trace f (i.castSucc :: l) (f i).succ

def Hamiltonian {n} (f : Choice n) : Prop :=
  ∃ l, Trace f l (Fin.last n) ∧ ((Fin.last n)::l).Nodup ∧
    ∀ v : Main n, v ∈ (Fin.last n)::l

private theorem full_perm {α} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hl : xs.length = ys.length)
    (all : ∀ a ∈ xs, a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    simp [this]
  | cons a xs ih =>
    have ha := all a (by simp)
    have hh := List.nodup_cons.mp hnd
    refine (List.Perm.cons a (ih hh.2 (ys := ys.erase a) ?_ ?_)).trans
      (List.perm_cons_erase ha).symm
    · rw [List.length_erase_of_mem ha]; simp at hl; omega
    · intro b hb
      have ne : b ≠ a := fun e => hh.1 (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (all b (by simp [hb]))

private theorem fin_values_injective {n} {f : Choice n} (surj : ∀ u, ∃ i, f i = u) :
    ∀ i j, f i = f j → i = j := by
  have good : (List.ofFn (fun i : Fin n => i)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.getElem_ofFn, ne_eq, Fin.mk.injEq]
    omega
  have perm := full_perm (ys := List.ofFn f) good (by simp)
    (fun a _ => List.mem_ofFn.mpr (surj a))
  have nod := List.pairwise_iff_getElem.mp (perm.nodup good)
  intro i j eqv
  apply Fin.ext
  apply Classical.byContradiction
  intro ne
  have between (a b : Fin n) (h : a.val < b.val) : f a ≠ f b := by
    simpa using nod a.val b.val (by simp) (by simp) h
  by_cases h : i.val < j.val
  · exact between i j h eqv
  · exact between j i (by omega) eqv.symm

private theorem proxy_hit {n} {f : Choice n} {u}
    (h : Reach f (.proxy u)) : ∃ i, f i = u := by
  cases h with
  | step _ last => cases last with | leafward i => exact ⟨i, rfl⟩

abbrev CanTrace {n} (f : Choice n) (v : Main n) := ∃ l, Trace f l v

private theorem back {n} {f : Choice n}
    (inj : ∀ i j, f i = f j → i = j) (i : Fin n)
    (h : CanTrace f (f i).succ) : CanTrace f i.castSucc := by
  obtain ⟨l, h⟩ := h
  generalize he : (f i).succ = v at h
  cases h with
  | start => exact False.elim (Fin.succ_ne_zero _ he)
  | next j pre =>
    have eqj := inj i j (Fin.succ_inj.mp he)
    subst j; exact ⟨_,pre⟩

private def active {n} (f : Choice n) : Vertex n → Prop
  | .main v => CanTrace f v
  | .proxy u => CanTrace f u.succ

private theorem canTrace_of_connected {n} {f : Choice n} (conn : ∀ v, Reach f v)
    (inj : ∀ i j, f i = f j → i = j) (v : Main n) : CanTrace f v := by
  have closed : ∀ {w}, Reach f w → active f w := by
    intro w h
    induction h with
    | root => exact ⟨_,.start⟩
    | step _ move ih =>
      cases move with
      | forward i | leafward i =>
        obtain ⟨_,h⟩ := ih
        exact ⟨_,.next i h⟩
      | backward i | leafback i => exact back inj i ih
  exact closed (conn (.main v))

private theorem trace_unique {n} {f : Choice n}
    (inj : ∀ i j, f i = f j → i = j)
    {xs ys a b} (p : Trace f xs a) (q : Trace f ys b) (eqv : a = b) : xs = ys := by
  induction p generalizing ys b with
  | start =>
    cases q with
    | start => rfl
    | next j _ => exact False.elim (Fin.succ_ne_zero _ eqv.symm)
  | next i _ ih =>
    cases q with
    | start => exact False.elim (Fin.succ_ne_zero _ eqv)
    | next j pre =>
      have eqj := inj i j (Fin.succ_inj.mp eqv)
      subst j
      rw [ih pre rfl]

private theorem trace_prior {n} {f : Choice n} {l v}
    (p : Trace f l v) (u : Main n) (h : u ∈ l) :
    ∃ k, Trace f k u ∧ k.length < l.length := by
  induction p with
  | start => simp at h
  | next i pre ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst u; exact ⟨_,pre,by simp⟩
    · obtain ⟨k,hk,hl⟩ := ih ht
      exact ⟨k,hk,by simp; omega⟩

private theorem trace_nodup {n} {f : Choice n}
    (inj : ∀ i j, f i = f j → i = j) {l v} (p : Trace f l v) :
    (v::l).Nodup := by
  induction p with
  | start => simp
  | next i pre ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro hm
    have path := Trace.next i pre
    obtain ⟨_,shorter,lt⟩ := trace_prior path _ hm
    have eqList := trace_unique inj shorter path rfl
    rw [eqList] at lt; omega

private theorem trace_follow {n} {f : Choice n} {l v}
    (p : Trace f l v) (i : Fin n) (h : i.castSucc ∈ l) : (f i).succ ∈ v::l := by
  induction p with
  | start => simp at h
  | next j _ ih =>
    rcases List.mem_cons.mp h with eqv | tail
    · have eqj : i = j := Fin.ext (congrArg (fun v : Main n => v.val) eqv)
      subst j; simp
    · exact List.mem_cons_of_mem _ (ih tail)

private theorem trace_start_mem {n} {f : Choice n} {l v}
    (p : Trace f l v) : (0 : Main n) ∈ v::l := by
  induction p with
  | start => simp
  | next _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem trace_spans {n} {f : Choice n} {l}
    (endPath : Trace f l (Fin.last n)) (all : ∀ v, CanTrace f v) (u : Main n) :
    u ∈ (Fin.last n)::l := by
  obtain ⟨_,p⟩ := all u
  induction p with
  | start => exact trace_start_mem endPath
  | next i _ ih =>
    rcases List.mem_cons.mp ih with eqv | hm
    · have he := congrArg Fin.val eqv
      simp at he
      exact False.elim (by omega)
    · exact trace_follow endPath i hm

private theorem main_reach {n} {f : Choice n} {l v}
    (p : Trace f l v) : Reach f (.main v) := by
  induction p with
  | start => exact .root
  | next i _ ih => exact .step ih (.forward i)

private theorem reachable_proxy_of_trace {n} {f : Choice n} {u : Fin n}
    (h : CanTrace f u.succ) : Reach f (.proxy u) := by
  obtain ⟨_,p⟩ := h
  generalize eqv : u.succ = v at p
  cases p with
  | start => exact False.elim (Fin.succ_ne_zero _ eqv)
  | next i pre =>
    have eu := Fin.succ_inj.mp eqv
    subst u
    exact .step (main_reach pre) (.leafward i)

/-- The §2 tree lemma. The Hamiltonian witness is an actual list covering
every main vertex once, beginning at zero and ending at n. -/
theorem hamiltonian_iff_tree {n} (f : Choice n) : Hamiltonian f ↔ Tree f := by
  constructor
  · rintro ⟨l,p,_,all⟩
    have directed (v : Main n) : CanTrace f v := by
      rcases List.mem_cons.mp (all v) with eqv | hm
      · subst v; exact ⟨l,p⟩
      · obtain ⟨k,shorter,_⟩ := trace_prior p v hm
        exact ⟨k,shorter⟩
    refine ⟨?_,edge_count n⟩
    intro v
    cases v with
    | main u => obtain ⟨_,t⟩ := directed u; exact main_reach t
    | proxy u => exact reachable_proxy_of_trace (directed u.succ)
  · rintro ⟨conn,_⟩
    have inj := fin_values_injective (fun u => proxy_hit (conn (.proxy u)))
    have all := canTrace_of_connected conn inj
    obtain ⟨l,p⟩ := all (Fin.last n)
    exact ⟨l,p,trace_nodup inj p,trace_spans p all⟩

/-- Restrict the choice to actual arcs of a supplied cut source graph. -/
def Allowed {n} (D : Main n → Main n → Prop) (f : Choice n) : Prop :=
  ∀ i, D i.castSucc (f i).succ

theorem source_choices_iff_trees {n} (D : Main n → Main n → Prop) :
    (∃ f : Choice n, Allowed D f ∧ Hamiltonian f) ↔
    (∃ f : Choice n, Allowed D f ∧ Tree f) := by
  simp only [hamiltonian_iff_tree]

/-- An ordinary walk in the cut source, recording its successive arcs in
reverse order, without preselecting outgoing arcs. The endpoint numbering
omits the sink among tails and the source among heads. -/
inductive SourceWalk {n} (D : Main n → Main n → Prop) :
    List (Fin n × Fin n) → Main n → Prop where
  | start : SourceWalk D [] 0
  | next (i j : Fin n) : SourceWalk D es i.castSucc → D i.castSucc j.succ →
      SourceWalk D ((i,j)::es) j.succ

def tailList {n} (es : List (Fin n × Fin n)) : List (Main n) :=
  es.map fun e => e.1.castSucc

def SourceHamiltonian {n} (D : Main n → Main n → Prop) : Prop :=
  ∃ es, SourceWalk D es (Fin.last n) ∧ ((Fin.last n)::tailList es).Nodup ∧
    ∀ v : Main n, v ∈ (Fin.last n)::tailList es

private theorem step_unique {n} {es : List (Fin n × Fin n)}
    (nd : (tailList es).Nodup) {i j k : Fin n}
    (h : (i,j) ∈ es) (g : (i,k) ∈ es) : j = k := by
  induction es with
  | nil => simp at h
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have good := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with eh | th <;> rcases List.mem_cons.mp g with eg | tg
    · exact (congrArg Prod.snd eh).trans (congrArg Prod.snd eg).symm
    · have eia : i = a := congrArg Prod.fst eh
      exact False.elim (good.1 (List.mem_map.mpr ⟨(i,k),tg,congrArg Fin.castSucc eia⟩))
    · have eia : i = a := congrArg Prod.fst eg
      exact False.elim (good.1 (List.mem_map.mpr ⟨(i,j),th,congrArg Fin.castSucc eia⟩))
    · exact ih good.2 th tg

private theorem source_legal {n D es v} (p : @SourceWalk n D es v)
    (e : Fin n × Fin n) (h : e ∈ es) : D e.1.castSucc e.2.succ := by
  induction p with
  | start => simp at h
  | next i j _ ok ih =>
    rcases List.mem_cons.mp h with h | h
    · subst e; exact ok
    · exact ih h

private theorem encode_trace {n D es v} (p : @SourceWalk n D es v)
    (f : Choice n) (agree : ∀ e ∈ es, f e.1 = e.2) :
    Trace f (tailList es) v := by
  induction p with
  | start => exact .start
  | next i j _ _ ih =>
    have eqv : f i = j := agree (i,j) (by simp)
    subst j
    exact .next i (ih (fun e he => agree _ (by simp [he])))

private theorem decode_trace {n D f l v} (allowed : @Allowed n D f) (p : Trace f l v) :
    ∃ es, SourceWalk D es v ∧ tailList es = l := by
  induction p with
  | start => exact ⟨[],.start,rfl⟩
  | next i _ ih =>
    obtain ⟨es,p,rfl⟩ := ih
    exact ⟨_,.next i (f i) p (allowed i),rfl⟩

/-- An ordinary unselected Hamiltonian path exists precisely when one allowed
choice yields a tree. Both sides quantify over all witnesses independently. -/
theorem source_path_iff_tree_choice {n} (D : Main n → Main n → Prop) :
    SourceHamiltonian D ↔ ∃ f, Allowed D f ∧ Tree f := by
  constructor
  · rintro ⟨es,p,nd,cover⟩
    have pick (i : Fin n) : ∃ j, (i,j) ∈ es := by
      rcases List.mem_cons.mp (cover i.castSucc) with eqv | listed
      · have he := congrArg Fin.val eqv
        simp at he; omega
      · obtain ⟨⟨a,b⟩,hab,he⟩ := List.mem_map.mp listed
        have eqi : a = i := Fin.ext (congrArg (fun v : Main n => v.val) he)
        exact ⟨b,eqi ▸ hab⟩
    let f : Choice n := fun i => Classical.choose (pick i)
    have hf (i : Fin n) : (i,f i) ∈ es := Classical.choose_spec (pick i)
    have agree (e : Fin n × Fin n) (h : e ∈ es) : f e.1 = e.2 :=
      step_unique (List.nodup_cons.mp nd).2 (hf e.1) h
    exact ⟨f,(fun i => source_legal p _ (hf i)),
           (hamiltonian_iff_tree f).mp ⟨_,encode_trace p f agree,nd,cover⟩⟩
  · rintro ⟨f,allowed,tree⟩
    obtain ⟨l,p,nd,cover⟩ := (hamiltonian_iff_tree f).mpr tree
    obtain ⟨es,walk,rfl⟩ := decode_trace allowed p
    exact ⟨es,walk,nd,cover⟩

private theorem trace_end_by_length {n} {f : Choice n} {xs ys a b}
    (p : Trace f xs a) (q : Trace f ys b) (h : xs.length = ys.length) : a = b := by
  induction p generalizing ys b with
  | start =>
    cases q with
    | start => rfl
    | next _ _ => simp at h
  | next i _ ih =>
    cases q with
    | start => simp at h
    | next j w =>
      have same := ih w (by simpa using h)
      have eqv : i = j := Fin.ext (congrArg (fun u : Main n => u.val) same)
      subst j; rfl

/-- A tree choice gives an injective time coordinate on its main vertices.
Every chosen main edge raises time by exactly one. -/
theorem tree_rank {n} {f : Choice n} (tree : Tree f) :
    ∃ rank : Main n → Nat, (∀ u v, rank u = rank v → u = v) ∧
      ∀ i, rank (f i).succ = rank i.castSucc + 1 := by
  have conn := tree.1
  have inj := fin_values_injective (fun u => proxy_hit (conn (.proxy u)))
  have all := canTrace_of_connected conn inj
  let path := fun v => Classical.choose (all v)
  have witness (v) : Trace f (path v) v := Classical.choose_spec (all v)
  refine ⟨fun v => (path v).length,?_,?_⟩
  · intro u v h; exact trace_end_by_length (witness u) (witness v) h
  · intro i
    have he := trace_unique inj (witness (f i).succ) (.next i (witness i.castSucc)) rfl
    exact congrArg List.length he

end DiceReduction.Graph