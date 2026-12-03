import DiceReduction.PlesnikHubs

namespace DiceReduction.Plesnik.Layout

private theorem ordered_bucket [DecidableEq B] (key : A→B) (xs : List A) (keys : List B)
    (nd : keys.Nodup) (b : B) :
    ((keys.flatMap (fun c=>xs.filter (fun x=>decide (key x=c)))).filter (fun x=>decide (key x=b))) =
    if b∈keys then xs.filter (fun x=>decide (key x=b)) else [] := by
  induction keys with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.filter_append,ih rest]
    by_cases eq : c=b
    · subst c
      simp [fresh,List.filter_filter]
    · have no : ((xs.filter (fun x=>decide (key x=c))).filter (fun x=>decide (key x=b)))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro x mem
        have val := of_decide_eq_true (List.mem_filter.mp mem).2
        simp [val,eq]
      simp [no,Ne.symm eq]

/-- From the source end of a variable slot the newest coupling is first.
After reversing the installation list, even repeated literals occur in the
same order as the physical split points along this exact directed slot. -/
theorem fan_slot_order (F : Formula n) (x : Fin n) (b : Bool) :
    (((grouped F).reverse.filter (fun o=>decide (target F o=(x,b)))).map (fun o=>Arm.fan o true)).reverse =
      stationArms F false (.variable x b) := by
  have ordered := ordered_bucket (target F) (occurrences F) (buckets n) (bucket_nodup n) (x,b)
  simp only [bucket_all,if_true] at ordered
  simp [stationArms,grouped,ordered]

end DiceReduction.Plesnik.Layout
