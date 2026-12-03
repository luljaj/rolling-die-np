import DiceReduction.PlesnikHubs

namespace DiceReduction.Plesnik.Layout
open SlotGraph

/-- Four or eight boundary terminals of the verified slot templates.
The Boolean indicates the destination end of an old slot. -/
def portTags (patch : Patch V) : List (Tag V × Bool) :=
  let ends := fun t : Tag V=>[(t,false),(t,true)]
  match patch with
  | .single (a,b) => [a,b].flatMap ends
  | .crossing (a,b) (c,d) => [a,d,b,c].flatMap ends

def rawTags {F : Formula n} (s : ScheduledHub F) :=
  s.boundary.flatMap (fun a=> if s.top then [(a.tag,true),(a.tag,false)] else [(a.tag,false),(a.tag,true)])

def numericTags {F : Formula n} (s : ScheduledHub F) :=
  if s.top then (rawTags s).reverse else
  match s.op with
  | .single _ => rawTags s
  | .crossing _ _ => (rawTags s).drop 2 ++ (rawTags s).take 2

/-- Exact directed endpoints after reflection of an upper disk and the
two-terminal rotation of a lower crossing disk. Equal variable names
are permitted at different arms. -/
theorem template_ports {F : Formula n} {s : ScheduledHub F} (h : s∈hubProgram F) :
    numericTags s=portTags s.op := by
  simp only [hubProgram,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_singleton] at h
  rcases h with ((⟨j,_,hp⟩|⟨o,_,rfl⟩)|⟨x,_,rfl⟩)|rfl
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hp
    cases p <;> by_cases even:j.val%2=0
    all_goals have parity : (j.val%2=1) ↔ ¬ j.val%2=0 := by omega
    all_goals simp [numericTags,rawTags,portTags,slabHub,ScheduledHub.boundary,packetArms,Packet.op,
      Arm.tag,even,parity,beq_eq_false_iff_ne,spanLink,Prod.swap]
  · rfl
  · rfl
  · rfl

end DiceReduction.Plesnik.Layout
