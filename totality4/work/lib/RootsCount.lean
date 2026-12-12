/-
  lib/RootsCount.lean — T46 shared library, cycle 318 (G6): x^e = 1 has exactly e solutions.

  Finite-field data (LibFFSum), q − 1 = n + 1 = (d'+1)(e'+1):
    powers_card   the list I of d-th powers (no duplicates) consists of roots of X^e = 1 and |I| ≥ e
    roots_count   #{x : x^e = 1} = e         (≤ by roots_le, ≥ by the d-th powers)
  Lean 4 core only, no axioms.
-/
import lib.PowResFF

namespace LibRootsCount
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibPowRes

variable {R : Type} [DecidableEq R] (K : CRing R) (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els)
  (hall : ∀ x, x ∈ els) (n : Nat) (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one)

include hK h10 hd hall hlen hfer in
theorem powers_card (d' e' : Nat) (hde : n + 1 = (d' + 1) * (e' + 1)) :
    let I := dd [] ((units K els).map (fun y => pw K y (d' + 1)))
    Dist I ∧ (∀ c, c ∈ I → pw K c (e' + 1) = K.one) ∧ e' + 1 ≤ I.length := by
  intro I
  let U := units K els
  have hI : Dist I := dd_dist _ [] trivial
  have hmemI : ∀ y, y ∈ U → pw K y (d' + 1) ∈ I := fun y hy =>
    dd_cover _ [] (LibFFInst.mem_map_of (fun y => pw K y (d' + 1)) hy)
  have hIform : ∀ c, c ∈ I → ∃ y, y ∈ U ∧ pw K y (d' + 1) = c := fun c hc => by
    cases dd_sub _ [] hc with
    | inl h0 => exact nomatch h0
    | inr h1 => exact mem_map_inv _ h1
  have hIne : ∀ c, c ∈ I → c ≠ K.zero := fun c hc => by
    obtain ⟨y, hy, e⟩ := hIform c hc
    rw [← e]; exact pw_ne K y (units_ne K els hy) hK h10 _
  have hIroot : ∀ c, c ∈ I → pw K c (e' + 1) = K.one := fun c hc => by
    obtain ⟨y, hy, e⟩ := hIform c hc
    rw [← e]; exact pow_res_conv K n hfer (d' + 1) (e' + 1) hde y (units_ne K els hy)
  have hfib : ∀ c, c ∈ I → (filt (fun y => decide (c = pw K y (d' + 1))) U).length ≤ d' + 1 := fun c hc =>
    roots_le K hK d' c (hIne c hc) _ (dist_filt _ (dist_filt _ hd)) (fun y hy => (of_decide_eq_true (mem_filt hy).2).symm)
  have hpart := partition_len (fun y => pw K y (d' + 1)) I hI U hmemI
  have hU : U.length = n + 1 := len_units K els hd hall n hlen
  have hle : (d' + 1) * (e' + 1) ≤ I.length * (d' + 1) := by
    rw [← hde, ← hU, hpart]; exact sum_le_const _ (d' + 1) I hfib
  exact ⟨hI, hIroot, Nat.le_of_mul_le_mul_left (by rw [show (d' + 1) * I.length = I.length * (d' + 1) by lib_nat]; exact hle)
    (Nat.zero_lt_succ d')⟩

include hK h10 hd hall hlen hfer in
/-- **#{x : x^e = 1} = e.** -/
theorem roots_count (d' e' : Nat) (hde : n + 1 = (d' + 1) * (e' + 1)) :
    (filt (fun x => decide (pw K x (e' + 1) = K.one)) els).length = e' + 1 := by
  apply Nat.le_antisymm
  · exact roots_le K hK e' K.one h10 _ (dist_filt _ hd) (fun x hx => of_decide_eq_true (mem_filt hx).2)
  · obtain ⟨hI, hroot, hcard⟩ := powers_card K hK h10 els hd hall n hlen hfer d' e' hde
    exact Nat.le_trans hcard (sub_len _ _ hI (fun c hc => filt_mem (hall c) (decide_eq_true (hroot c hc))))

end LibRootsCount

#print axioms LibRootsCount.powers_card
#print axioms LibRootsCount.roots_count
