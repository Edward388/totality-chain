/-
  ym/LinkBox — T45, CL1-b3 (Band0, region of BandP, step 47m-15ap): the full form on the links is n copies of the scalar form, and the numbers at the root.
  The link in the direction i at the site y has the number σ(N i + y), σ a permutation of the numbers below N n (HYPOTHESIS on the numbering).
    copy    the pivots of Σ_i W(A_i) are ∏ p(W)ⁿ for every such numbering
    fc_w    Σ_{i,j} |d_i A_j|² + μ Σ |A_j|² = Σ_j W(A_j), W the scalar form with the mass μ
    root    **(δA)(y)² ≤ 4 n Σ |A_i|²** at every site
    root_t  the same in the numbers of ym/RootLow: the hypothesis hg of RootLow.low with g = 4 n
  The tree and the box are not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SiteForm

namespace LinkBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open OrthSys OpHodge SiteForm
open PivAdd (PD pd)
open PivFun (su Is)
open ModeSum (su_ext su_add su_mul su_nn su_swap su_zero)
open GaugePiv (Lm)
open RootLow (cj ip kb ww rq)
open RootTop (cz)
open NumSys (Nm')
open SU2Char (cN)

/-! ## copies -/

theorem cp_su (N : Nat) (D : PD N) (W : (Nat → Q) → Q) (hD : Is N D W) (f : Nat → Q) : ∀ k, PivCat.cp N W f k = su k (fun i => W (fun y => f (N * i + y)))
  | 0 => rfl
  | k + 1 => by
    show ratR.add (W (PivCat.mx (N * k) (fun _ _ => ratR.zero) f)) (PivCat.cp N W f k) = ratR.add (W (fun y => f (N * k + y))) (su k (fun i => W (fun y => f (N * i + y))))
    rw [cp_su N D W hD f k, PivSum.sees N D W hD (PivCat.mx (N * k) (fun _ _ => ratR.zero) f) (fun y => f (N * k + y)) (fun i _ => by
      show ratR.add (f (N * k + i)) (su (N * k) (fun j => ratR.mul ratR.zero (f j))) = f (N * k + i)
      rw [su_ext (N * k) (fun j => ratR.mul ratR.zero (f j)) (fun _ => ratR.zero) (fun j _ => by lib_ring), su_zero]
      generalize f (N * k + i) = z
      lib_ring)]

/-- **copies in any numbering** -/
theorem copy (N n : Nat) (DW : PD N) (W : (Nat → Q) → Q) (hW : Is N DW W) (σ : Nat → Nat) (hm : ∀ i, i < N * n → σ i < N * n) (hi : ∀ i j, i < N * n → j < N * n → σ i = σ j → i = j)
    (D : PD (N * n)) (hD : Is (N * n) D (fun A => su n (fun i => W (fun y => A (σ (N * i + y)))))) : pd (N * n) D = PivGau.pc (pd N DW) n := by
  obtain ⟨E, e1, e2⟩ := PivCat.copies N DW W hW n
  exact (PivPer.per (N * n) E D (fun f => su n (fun i => W (fun y => f (N * i + y)))) σ hm hi ⟨e1.1, fun f => (e1.2 f).trans (cp_su N DW W hW f n)⟩ hD).trans e2

/-- one term of a sum -/
theorem term (f : Nat → Q) (h : ∀ i, ratO.le ratR.zero (f i)) : ∀ n i, i < n → ratO.le (f i) (su n f)
  | 0, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, i, hi => by
    have p := su_nn n f (fun i _ => h i)
    cases Nat.lt_or_ge i n with
    | inl l =>
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (h n) (to_sub ratR ratO _ _ (term f h n i l))) ?_
      show ratR.add (ratR.add (f n) (su n f)) (ratR.neg (f i)) = _
      lib_ring
    | inr l =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) l
      subst e
      refine of_cert ratR ratO _ _ _ p ?_
      show ratR.add (ratR.add (f i) (su i f)) (ratR.neg (f i)) = _
      lib_ring

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (n N : Nat) (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s N κ κ')

/-- the scalar form with the mass μ -/
def Ws (μ : Q) (f : Nat → Q) : Q := ratR.add (su N (fun i => ratR.mul (Lm N (Lp U R n κ κ') f i) (f i))) (ratR.mul μ (su N (fun i => ratR.mul (f i) (f i))))

include hs o hN in
/-- **the full form** -/
theorem fc_w (μ : Q) (ν : Nat → Nat → Nat) (A : Nat → Q) : Fc (s := s) U n μ (fl κ' ν A) = su n (fun j => Ws U R n N κ κ' μ (fun y => A (ν j y))) := by
  unfold Fc Ws
  rw [su_add, su_mul, su_swap]
  refine congr (congrArg ratR.add (su_ext n _ _ (fun j _ => ?_))) (congrArg (ratR.mul μ) (su_ext n _ _ (fun j _ => ?_)))
  · exact (lp_e hs U R o n N κ κ' hN (fun y => A (ν j y)) (fun y => A (ν j y))).symm
  · exact s_n N κ κ' hN _ _ (fun i hi => by
      show ratR.mul (A (ν j (κ' (κ i)))) (A (ν j (κ' (κ i)))) = _
      rw [hN.2.2.1 i hi])

include hN in
/-- a value -/
theorem val (f : X → Q) (q : Nat) (hq : q < N) : ratO.le (ratR.mul (f (κ q)) (f (κ q))) (nm (s := s) f) := by
  unfold nm
  rw [hN.2.2.2]
  exact term (fun i => ratR.mul (f (κ i)) (f (κ i))) (fun _ => TwistGap.sq0 ratR ratO _) N q hq

include hs o in
theorem nm_r (i : Nat) (f : X → Q) : nm (s := s) (R i f) = nm (s := s) f := by
  have a := (o i).dl (R i f) f
  rw [ratR.one_mul, hs.ex (fun x => ratR.mul (U i (R i f) x) (f x)) (fun x => ratR.mul (f x) (f x)) (fun x => by rw [(o i).tr f x])] at a
  exact a.symm

include hs o hN in
/-- **the divergence at a site** -/
theorem root (A : Nat → X → Q) (q : Nat) (hq : q < N) : ratO.le (ratR.mul (dv R n A (κ q)) (dv R n A (κ q))) (ratR.mul (ratR.mul (cN ratR n) (ratR.mul t2 t2)) (su n (fun i => nm (s := s) (A i)))) := by
  have t0 : ratO.le ratR.zero t2 := nn_add ratR ratO _ _ RootLow.o1 RootLow.o1
  have c0 := SU2CharExp.cN_nn ratR ratO RootLow.o1 n
  refine ratO.le_trans _ _ _ (RootPiv.cs n (fun i => db R i (A i) (κ q))) ?_
  have e : ∀ i, ratO.le ratR.zero (ratR.add (ratR.mul (ratR.mul t2 t2) (nm (s := s) (A i))) (ratR.neg (ratR.mul (db R i (A i) (κ q)) (db R i (A i) (κ q))))) := fun i => by
    have a := val (s := s) N κ κ' hN (R i (A i)) q hq
    rw [nm_r hs U R o i (A i)] at a
    have b := val (s := s) N κ κ' hN (A i) q hq
    have c := TwistGap.sq0 ratR ratO (ratR.add (R i (A i) (κ q)) (A i (κ q)))
    refine R2aAbs.leq ratR ratO _ _ ?_ |> ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ t0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b))) c)
    unfold db t2
    generalize R i (A i) (κ q) = x
    generalize A i (κ q) = y
    generalize nm (s := s) (A i) = z
    lib_ring
  have p := su_nn n _ (fun i _ => e i)
  rw [su_add, su_mul] at p
  have ng : su n (fun i => ratR.neg (ratR.mul (db R i (A i) (κ q)) (db R i (A i) (κ q)))) = ratR.neg (su n (fun i => ratR.mul (db R i (A i) (κ q)) (db R i (A i) (κ q)))) := by
    rw [su_ext n _ (fun i => ratR.mul (ratR.neg ratR.one) (ratR.mul (db R i (A i) (κ q)) (db R i (A i) (κ q)))) (fun i _ => by lib_ring), su_mul]
    generalize su n (fun i => ratR.mul (db R i (A i) (κ q)) (db R i (A i) (κ q))) = z
    lib_ring
  rw [ng] at p
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ c0 p) ?_
  generalize su n (fun i => ratR.mul (db R i (A i) (κ q)) (db R i (A i) (κ q))) = x
  generalize su n (fun i => nm (s := s) (A i)) = y
  generalize cN ratR n = z
  lib_ring
end

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (n r a b : Nat)
  (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s (r + a) κ κ') (ν : Nat → Nat → Nat) (hν : ∀ i y, i < n → y < r + a → ν i y < a + b)

include hs o hN hν in
/-- **the numbers at the root** -/
theorem root_t (q : Nat) (hq : q < r) (φ B : Nat → Q) :
    ratO.le (ratR.mul (rq a b (fun q i => Lp U R n κ κ' q (r + i)) (fun q j => Dm R n κ κ' ν q (a + j)) q φ B) (rq a b (fun q i => Lp U R n κ κ' q (r + i)) (fun q j => Dm R n κ κ' ν q (a + j)) q φ B))
      (ratR.mul (ratR.mul (cN ratR n) (ratR.mul t2 t2)) (ratR.add (su n (fun i => nm (s := s) (Bf a κ' ν B i))) (ww a b (fun i j => Lp U R n κ κ' (r + i) (r + j)) (fun i j => Dm R n κ κ' ν (r + i) (a + j)) φ B))) := by
  have hq' : q < r + a := Nat.lt_of_lt_of_le hq (Nat.le_add_right r a)
  have eD : ∀ k, dv R n (Bf a κ' ν B) (κ k) = su b (fun j => ratR.mul (Dm R n κ κ' ν k (a + j)) (B j)) := fun k => (dv_m U R o n (r + a) κ κ' hN (a + b) ν hν (cj a (fun _ => ratR.zero) B) k).trans (cz a b (Dm R n κ κ' ν k) B)
  have eL : ∀ k, lp U R n (Pf r κ' φ) (κ k) = su a (fun j => ratR.mul (Lp U R n κ κ' k (r + j)) (φ j)) := fun k => (lp_m U R o n (r + a) κ κ' hN (cj r (fun _ => ratR.zero) φ) k).trans (cz r a (Lp U R n κ κ' k) φ)
  have eP : ∀ k, k < r + a → Pf r κ' φ (κ k) = cj r (fun _ => ratR.zero) φ k := fun k hk => congrArg (cj r (fun _ => ratR.zero) φ) (hN.2.2.1 k hk)
  have h := root hs U R o n (r + a) κ κ' hN (gg U (Bf a κ' ν B) (Pf r κ' φ)) q hq'
  have e2 : s (fun x => ratR.mul (dv R n (Bf a κ' ν B) x) (Pf r κ' φ x)) = su a (fun i => ratR.mul (su b (fun j => ratR.mul (Dm R n κ κ' ν (r + i) (a + j)) (B j))) (φ i)) :=
    (s_n (r + a) κ κ' hN _ (fun i => ratR.mul (su b (fun j => ratR.mul (Dm R n κ κ' ν i (a + j)) (B j))) (cj r (fun _ => ratR.zero) φ i)) (fun i hi => by
      show ratR.mul (dv R n (Bf a κ' ν B) (κ i)) (Pf r κ' φ (κ i)) = _
      rw [eD i, eP i hi])).trans (cz r a (fun i => su b (fun j => ratR.mul (Dm R n κ κ' ν i (a + j)) (B j))) φ)
  have e3 : s (fun x => ratR.mul (lp U R n (Pf r κ' φ) x) (Pf r κ' φ x)) = su a (fun i => ratR.mul (su a (fun j => ratR.mul (Lp U R n κ κ' (r + i) (r + j)) (φ j))) (φ i)) :=
    (s_n (r + a) κ κ' hN _ (fun i => ratR.mul (su a (fun j => ratR.mul (Lp U R n κ κ' i (r + j)) (φ j))) (cj r (fun _ => ratR.zero) φ i)) (fun i hi => by
      show ratR.mul (lp U R n (Pf r κ' φ) (κ i)) (Pf r κ' φ (κ i)) = _
      rw [eL i, eP i hi])).trans (cz r a (fun i => su a (fun j => ratR.mul (Lp U R n κ κ' i (r + j)) (φ j))) φ)
  rw [dv_g U R o n (Bf a κ' ν B) (Pf r κ' φ) (κ q), eD q, eL q, mass hs U R o n (Bf a κ' ν B) (Pf r κ' φ), e2, e3, ratR.add_comm (su b _) (su a _)] at h
  exact h
end

end LinkBox
#print axioms LinkBox.cp_su
#print axioms LinkBox.copy
#print axioms LinkBox.term
#print axioms LinkBox.fc_w
#print axioms LinkBox.val
#print axioms LinkBox.nm_r
#print axioms LinkBox.root
#print axioms LinkBox.root_t
