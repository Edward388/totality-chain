/-
  hodge/CoefCauchy.lean — HODGE goal HC-T3c0 (the coefficient factor of pullTerm): if a coefficient of a form
  satisfies the continuity clause of BasicForm2 (stmt/hodgef/Basic2.ContCoefS) and the point zs (a list of N + 1
  complex Cauchy numbers) has its squared norm sum in [1/R^2, R^2] for every approximation index from some N1 on,
  then n => coef(zs evaluated at n) is a complex Cauchy number.
    common_n       finitely many Cauchy numbers: a common index for e
    nth_ev         the i-th entry of the evaluated list
    len_ev         length of the evaluated list
    coef_cauchy    the statement
  Lean 4 core plus hodge/CauchyDet, stmt/hodgef/Basic2. Proofs by hand.
-/
import hodge.CauchyDet
import stmt.hodgef.Basic2

namespace CoefCauchy
open Open.HodgeF LibRat Open.RQ

/-- **A common index for finitely many Cauchy numbers.** -/
theorem common_n (e : Q) (he : PosQ e) : ∀ zs : List CR, (∀ c, c ∈ zs → CauchyC c) →
    ∃ N, ∀ c, c ∈ zs → ∀ m n, N ≤ m → N ≤ n → leQ (gnorm2 (gsub (c m) (c n))) (mulQ e e)
  | [], _ => ⟨0, fun _ h => nomatch h⟩
  | c :: zs, h => by
    obtain ⟨N1, h1⟩ := h c (List.Mem.head _) e he
    obtain ⟨N2, h2⟩ := common_n e he zs (fun d hd => h d (List.Mem.tail _ hd))
    refine ⟨N1 + N2, fun d hd m n hm hn => ?_⟩
    cases hd with
    | head _ => exact h1 m n (LibCauchy.le_l hm) (LibCauchy.le_l hn)
    | tail _ hd' => exact h2 d hd' m n (LibCauchy.le_r hm) (LibCauchy.le_r hn)

theorem nth_ev : ∀ (r : List CR) (i n : Nat), nthD (r.map (fun f => f n)) i gzero = nthD r i zeroC n :=
  CauchyDet.nth_ev

theorem len_ev : ∀ (r : List CR) (n : Nat), (r.map (fun f => f n)).length = r.length
  | [], _ => rfl
  | _ :: r, n => congrArg Nat.succ (len_ev r n)

theorem nth_mem : ∀ (r : List CR) (i : Nat), i < r.length → nthD r i zeroC ∈ r
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: r, i + 1, h => List.Mem.tail _ (nth_mem r i (Nat.lt_of_succ_lt_succ h))

/-- **The coefficient of a form at a Cauchy point is Cauchy.** -/
theorem coef_cauchy (N : Nat) (ω : Form) (hc : ContCoefS N ω) (τ : FTerm) (hτ : τ ∈ ω) (zs : List CR)
    (hl : zs.length = N + 1) (hz : ∀ c, c ∈ zs → CauchyC c) (R : Q) (hR : PosQ R) (N1 : Nat)
    (hlo : ∀ n, N1 ≤ n → leQ (invQ (mulQ R R)) (sumQL ((zs.map (fun c => c n)).map gnorm2)))
    (hhi : ∀ n, N1 ≤ n → leQ (sumQL ((zs.map (fun c => c n)).map gnorm2)) (mulQ R R)) :
    CauchyC (fun n => τ.coef (zs.map (fun c => c n))) := fun e he => by
  obtain ⟨δ, hδ, hδc⟩ := hc τ hτ R e hR he
  obtain ⟨N2, h2⟩ := common_n δ hδ zs hz
  refine ⟨N1 + N2, fun m n hm hn => ?_⟩
  refine hδc _ _ ((len_ev zs m).trans hl) ((len_ev zs n).trans hl)
    (hlo m (LibCauchy.le_l hm)) (hhi m (LibCauchy.le_l hm)) (hlo n (LibCauchy.le_l hn)) (hhi n (LibCauchy.le_l hn))
    (fun i hi => ?_)
  rw [nth_ev zs i m, nth_ev zs i n]
  exact h2 _ (nth_mem zs i (by rw [hl]; exact Nat.lt_succ_of_le hi)) m n (LibCauchy.le_r hm) (LibCauchy.le_r hn)

end CoefCauchy

#print axioms CoefCauchy.common_n
#print axioms CoefCauchy.nth_ev
#print axioms CoefCauchy.len_ev
#print axioms CoefCauchy.nth_mem
#print axioms CoefCauchy.coef_cauchy
