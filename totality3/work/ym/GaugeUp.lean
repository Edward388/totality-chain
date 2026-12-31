/-
  ym/GaugeUp — T45, CL1-b3 (Band0, region of BandP, step 47m-15ar): the upper bound of the gauge-fixed form by the scalar form.
    up       if μ' n(B) ≤ μ (the mass of B + dφ) for all φ, then ∏p(|L ψ|²) ∏p(c(B) + μ' n(B)) ≤ ∏p(T), T the full form of ym/RootLow
    mass_t   the mass of B + dφ in numbers
    up_box   for the maps and the numbering of ym/GaugeLow: **(∏p(L))² ∏p(|curl B|² + μ' |B|²) ≤ W⁴**, L the Laplacian off the root and W = ∏p(Δ + μ)
  The hypothesis on the masses (the tree gives B back from B + dφ) and the comparison of L with Δ + μ are not proved here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GaugeLow

namespace GaugeUp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open OrthSys OpHodge SiteForm LinkBox GaugeLow
open PivAdd (PD pd mono)
open PivFun (su Is mf sur)
open ModeSum (su_ext su_nn)
open BoxPiv (fin)
open PivCat (mx)
open GaugePiv (Lm sol tri rt rt_1 rt_2 rt_m rt_i)
open RootLow (cj Tt ip kb ww rq lk o1)
open RootTop (cz)
open NumSys (Nm')
open TreeNum (mt)

section
variable (a b r : Nat) (l : Nat → Nat → Q) (ls : ∀ i j, i < a → j < a → l i j = l j i) (DL : PD a) (hL : Is a DL (fun f => su a (fun i => ratR.mul (Lm a l f i) (f i))))
  (K ro kr : Nat → Nat → Q) (cB nB : (Nat → Q) → Q) (μ μ' : Q)

include ls hL in
/-- **the upper bound** -/
theorem up (hn : ∀ φ B, ratO.le (ratR.mul μ' (nB B)) (ratR.mul μ (ratR.add (nB B) (ww a b l K φ B)))) (D1 : PD a) (h1 : Is a D1 (fun f => su a (fun i => ratR.mul (Lm a l f i) (Lm a l f i))))
    (DH : PD b) (hH : Is b DH (fun B => ratR.add (cB B) (ratR.mul μ' (nB B)))) (D : PD (b + a)) (F : (Nat → Q) → Q) (hD : Is (b + a) D F) (M : Nat → Nat → Q)
    (h : ∀ f φ B : Nat → Q, (∀ i, i < a → f i = φ i) → (∀ j, j < b → f (a + j) = B j) → F (mf M f) = Tt a b r l K ro kr cB nB μ φ B) :
    ratO.le (ratR.mul (pd a D1) (pd b DH)) (pd (b + a) D) := by
  obtain ⟨E1, a1, a2⟩ := tri (b + a) D F hD M
  obtain ⟨E2, b1, b2, b3⟩ := PivPer.all (b + a) (rt a b) (rt_m a b) (rt_i a b) E1 a1.1
  obtain ⟨k, hk⟩ := fin (fun _ => ratR.zero) (fun j g => ∀ i, i < a → Lm a l g i = K i j) b (fun j _ => sol a l ls DL hL (fun i => K i j))
  obtain ⟨EX, hX, eX⟩ := PivCat.cat a b (fun i j => k j i) D1 DH _ _ h1 hH
  rw [← a2, ← b3, ← eX]
  refine mono (b + a) EX E2 hX.1 b1 (fun x => ?_)
  rw [← sur (b + a) x]
  generalize PivFun.fe (b + a) x = f
  have q : PivAdd.S (b + a) E2 (PivFun.tv (b + a) f) = F (mf M (fun i => f (rt a b i))) := (b2 f).trans (a1.2 _)
  rw [q, hX.2, h (fun i => f (rt a b i)) (fun i => f (b + i)) f (fun i hi => congrArg f (rt_1 a b i hi)) (fun j _ => congrArg f (rt_2 a b j))]
  show ratO.le (ratR.add (su a (fun i => ratR.mul (Lm a l (mx b (fun i j => k j i) f) i) (Lm a l (mx b (fun i j => k j i) f) i))) (ratR.add (cB f) (ratR.mul μ' (nB f)))) _
  unfold Tt
  rw [su_ext a (fun i => ratR.mul (ratR.add (Lm a l (fun i => f (b + i)) i) (kb b K f i)) (ratR.add (Lm a l (fun i => f (b + i)) i) (kb b K f i)))
    (fun i => ratR.mul (Lm a l (mx b (fun i j => k j i) f) i) (Lm a l (mx b (fun i j => k j i) f) i)) (fun i hi => by
      have e : ratR.add (Lm a l (fun i => f (b + i)) i) (kb b K f i) = Lm a l (mx b (fun i j => k j i) f) i := lk a b l K k hk (fun i => f (b + i)) f i hi
      rw [e])]
  have p1 := hn (fun i => f (b + i)) f
  have p2 := su_nn r (fun q => ratR.mul (rq a b ro kr q (fun i => f (b + i)) f) (rq a b ro kr q (fun i => f (b + i)) f)) (fun _ _ => TwistGap.sq0 ratR ratO _)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p2 (to_sub ratR ratO _ _ p1)) ?_
  generalize su a (fun i => ratR.mul (Lm a l (mx b (fun i j => k j i) f) i) (Lm a l (mx b (fun i j => k j i) f) i)) = x1
  generalize su r (fun q => ratR.mul (rq a b ro kr q (fun i => f (b + i)) f) (rq a b ro kr q (fun i => f (b + i)) f)) = x2
  generalize ww a b l K (fun i => f (b + i)) f = x3
  lib_ring
end

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (cm : ∀ i j f x, U i (U j f) x = U j (U i f) x) (n r a b : Nat)
  (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s (r + a) κ κ')

include hs o hN in
/-- **the mass in numbers** -/
theorem mass_t (ν : Nat → Nat → Nat) (hν : ∀ i y, i < n → y < r + a → ν i y < a + b) (φ B : Nat → Q) : su n (fun i => nm (s := s) (gg U (Bf a κ' ν B) (Pf r κ' φ) i)) =
    ratR.add (su n (fun i => nm (s := s) (Bf a κ' ν B i))) (ww a b (fun i j => Lp U R n κ κ' (r + i) (r + j)) (fun i j => Dm R n κ κ' ν (r + i) (a + j)) φ B) := by
  have eD : ∀ k, dv R n (Bf a κ' ν B) (κ k) = su b (fun j => ratR.mul (Dm R n κ κ' ν k (a + j)) (B j)) := fun k => (dv_m U R o n (r + a) κ κ' hN (a + b) ν hν (cj a (fun _ => ratR.zero) B) k).trans (cz a b (Dm R n κ κ' ν k) B)
  have eL : ∀ k, lp U R n (Pf r κ' φ) (κ k) = su a (fun j => ratR.mul (Lp U R n κ κ' k (r + j)) (φ j)) := fun k => (lp_m U R o n (r + a) κ κ' hN (cj r (fun _ => ratR.zero) φ) k).trans (cz r a (Lp U R n κ κ' k) φ)
  have eP : ∀ k, k < r + a → Pf r κ' φ (κ k) = cj r (fun _ => ratR.zero) φ k := fun k hk => congrArg (cj r (fun _ => ratR.zero) φ) (hN.2.2.1 k hk)
  have e2 : s (fun x => ratR.mul (dv R n (Bf a κ' ν B) x) (Pf r κ' φ x)) = su a (fun i => ratR.mul (su b (fun j => ratR.mul (Dm R n κ κ' ν (r + i) (a + j)) (B j))) (φ i)) :=
    (s_n (r + a) κ κ' hN _ (fun i => ratR.mul (su b (fun j => ratR.mul (Dm R n κ κ' ν i (a + j)) (B j))) (cj r (fun _ => ratR.zero) φ i)) (fun i hi => by
      show ratR.mul (dv R n (Bf a κ' ν B) (κ i)) (Pf r κ' φ (κ i)) = _
      rw [eD i, eP i hi])).trans (cz r a (fun i => su b (fun j => ratR.mul (Dm R n κ κ' ν i (a + j)) (B j))) φ)
  have e3 : s (fun x => ratR.mul (lp U R n (Pf r κ' φ) x) (Pf r κ' φ x)) = su a (fun i => ratR.mul (su a (fun j => ratR.mul (Lp U R n κ κ' (r + i) (r + j)) (φ j))) (φ i)) :=
    (s_n (r + a) κ κ' hN _ (fun i => ratR.mul (su a (fun j => ratR.mul (Lp U R n κ κ' i (r + j)) (φ j))) (cj r (fun _ => ratR.zero) φ i)) (fun i hi => by
      show ratR.mul (lp U R n (Pf r κ' φ) (κ i)) (Pf r κ' φ (κ i)) = _
      rw [eL i, eP i hi])).trans (cz r a (fun i => su a (fun j => ratR.mul (Lp U R n κ κ' i (r + j)) (φ j))) φ)
  rw [mass hs U R o n (Bf a κ' ν B) (Pf r κ' φ), e2, e3]
  rfl
end

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (cm : ∀ i j f x, U i (U j f) x = U j (U i f) x) (r a b : Nat)
  (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s (r + a) κ κ') (σ t1 t2 : Nat → Nat) (hb : Nb 4 (r + a) (a + b) σ t1 t2) (hM : (r + a) * 4 = a + b)
  (p : Nat → Nat → Q) (hp : ∀ φ i, i < a → dd' U r κ κ' t1 t2 φ i = ratR.add (φ i) (su i (fun j => ratR.mul (p i j) (φ j))))

set_option maxHeartbeats 2000000 in
include hs o cm hN hb hM hp in
/-- **the upper bound for the box** -/
theorem up_box (μ μ' : Q) (hn : ∀ φ B : Nat → Q, ratO.le (ratR.mul μ' (su 4 (fun i => nm (s := s) (Bf a κ' (fun i y => σ ((r + a) * i + y)) B i))))
      (ratR.mul μ (su 4 (fun i => nm (s := s) (gg U (Bf a κ' (fun i y => σ ((r + a) * i + y)) B) (Pf r κ' φ) i)))))
    (DW : PD (r + a)) (hW : Is (r + a) DW (Ws U R 4 (r + a) κ κ' μ)) (DL : PD a) (hL : Is a DL (fun φ => su a (fun i => ratR.mul (Lm a (fun i j => Lp U R 4 κ κ' (r + i) (r + j)) φ i) (φ i)))) (DH : PD b)
    (hH : Is b DH (fun B => ratR.add (cB (s := s) U 4 (Bf a κ' (fun i y => σ ((r + a) * i + y)) B)) (ratR.mul μ' (su 4 (fun i => nm (s := s) (Bf a κ' (fun i y => σ ((r + a) * i + y)) B i)))))) :
    ratO.le (ratR.mul (ratR.mul (pd a DL) (pd a DL)) (pd b DH)) (ratR.mul (ratR.mul (pd (r + a) DW) (pd (r + a) DW)) (ratR.mul (pd (r + a) DW) (pd (r + a) DW))) := by
  obtain ⟨D, hD, eD⟩ := four hs U R o r a b κ κ' hN σ t1 t2 hb hM μ DW hW
  have ls : ∀ i j, i < a → j < a → Lp U R 4 κ κ' (r + i) (r + j) = Lp U R 4 κ κ' (r + j) (r + i) := fun i j hi hj => lp_s hs U R o 4 (r + a) κ κ' hN _ _ (Nat.add_lt_add_left hi r) (Nat.add_lt_add_left hj r)
  obtain ⟨D1, h1, e1⟩ := GaugePiv.sqx a (fun i j => Lp U R 4 κ κ' (r + i) (r + j)) ls DL hL
  rw [← eD, ← e1]
  exact up a b r (fun i j => Lp U R 4 κ κ' (r + i) (r + j)) ls DL hL (fun i j => Dm R 4 κ κ' (fun i y => σ ((r + a) * i + y)) (r + i) (a + j)) (fun q i => Lp U R 4 κ κ' q (r + i))
    (fun q j => Dm R 4 κ κ' (fun i y => σ ((r + a) * i + y)) q (a + j)) (fun B => cB (s := s) U 4 (Bf a κ' (fun i y => σ ((r + a) * i + y)) B)) (fun B => su 4 (fun i => nm (s := s) (Bf a κ' (fun i y => σ ((r + a) * i + y)) B i)))
    μ μ' (fun φ B => by
      have z := hn φ B
      rw [mass_t hs U R o 4 r a b κ κ' hN (fun i y => σ ((r + a) * i + y)) hb.lt φ B] at z
      exact z) D1 h1 DH hH D _ hD (mt a p (cc U r a κ κ' t1 t2))
    (fun f φ B u1 u2 => (fc_e U R o 4 μ _ _ hs (fun i hi x => fl_g U R o 4 r a b κ κ' hN σ t1 t2 hb p hp f φ B u1 u2 i hi x)).trans (form hs U R o cm 4 r a b κ κ' hN (fun i y => σ ((r + a) * i + y)) hb.lt μ φ B))
end

end GaugeUp
#print axioms GaugeUp.up
#print axioms GaugeUp.mass_t
#print axioms GaugeUp.up_box
