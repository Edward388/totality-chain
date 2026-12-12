/-
  stmt/clay/SmoothFin — T45C-b3: Smooth SU2.  For X in the Lie algebra T of SU(2) and each of the ten equations f,
  every t^k coefficient of f(exp_k(tX)) vanishes: stmt/clay/SmoothSU2.smooth_k, whose finite hypotheses (degrees,
  the two bilinear identities as MPNorm checks, B(I, I) and f(I)) are checked equation by equation in the kernel.
  Lean 4 core only, no axioms.
-/
import stmt.clay.SmoothSU2

namespace Open.YangMillsC.SmoothFin

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.TanSU2 Open.YangMillsC.PowSU2 Open.YangMillsC.SmoothSU2

/-- an index of a member of a list -/
theorem idx_of (l : List MP) (f : MP) (h : f ∈ l) : ∃ k, Nat.blt k l.length = true ∧ nthL l k = f := by
  induction h with
  | head as => exact ⟨0, rfl, rfl⟩
  | tail b _ ih =>
    obtain ⟨k, hk, he⟩ := ih
    exact ⟨k + 1, hk, he⟩

/-- the ten equations, one kernel check each -/
theorem fin_k (X : LM) (e : Ent X) : ∀ k, Nat.blt k 10 = true →
    ∀ n, coefT n (atM 2 (expT 2 X n) (nthL SU2.all k)) = zeroQ
  | 0 => fun _ => smooth_k X e 0 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl
  | 1 => fun _ => smooth_k X e 1 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl
  | 2 => fun _ => smooth_k X e 2 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl
  | 3 => fun _ => smooth_k X e 3 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl
  | 4 => fun _ => smooth_k X e 4 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl
  | 5 => fun _ => smooth_k X e 5 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl
  | 6 => fun _ => smooth_k X e 6 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl
  | 7 => fun _ => smooth_k X e 7 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl
  | 8 => fun _ => smooth_k X e 8 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl
  | 9 => fun _ => smooth_k X e 9 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl
  | _ + 10 => fun h => Bool.noConfusion (show false = true from h)

/-- **Smooth SU2** -/
theorem smooth_su2 : Smooth SU2 := by
  intro X hX f hf k
  have hX' := (inT_su2 X).1 hX
  have e := ent_of X hX'.1 hX'.2
  obtain ⟨j, hj, he⟩ := idx_of SU2.all f hf
  rw [← he]
  exact fin_k X e j hj k

end Open.YangMillsC.SmoothFin

#print axioms Open.YangMillsC.SmoothFin.idx_of
#print axioms Open.YangMillsC.SmoothFin.fin_k
#print axioms Open.YangMillsC.SmoothFin.smooth_su2
