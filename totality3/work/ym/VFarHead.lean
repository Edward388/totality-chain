/-
  ym/VFarHead — T45, W-pos, pair route, step e9b: the far head of the pair tail at m = 10·a³ is negligible on region I,
  with an explicit bound (no limit is taken):
    dec      3 ≤ a·(a·x)  ⇒  (1 − x)^{2a⁴}·6a² ≤ 1;   dec10   w^m·(6a²)^10 ≤ 1  for w = (1 − x)^{2a}, m = 10a³
    gq_abs   |p_d| ≤ c_d, e ≥ m  ⇒  |P₃(e)·w^e·q^{e²}| ≤ (c₀ + (c₁e + c₂e²))·w^m
    hs_abs8  |hsum(G; m)| ≤ 1024·B  when |G(m + r)| ≤ B for r < 8
  Lean 4 core only, no axioms.
-/
import ym.VRemP
import ym.VHead8
import ym.VPairBoole
import ym.Bern
import ym.N0BandM
import ym.HeatClass
import ym.GKS2

namespace VFarHead

open YMChain LinkIntegral SU2Char VRemP

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## absolute values -/

theorem ab_add (a A b B : R) (ha : Ab K O A a) (hb : Ab K O B b) : Ab K O (K.add A B) (K.add a b) :=
  VPairRem.add_abs K O a A b B ha hb

theorem ab_cN (h1 : O.le K.zero K.one) (n : Nat) (a A : R) (ha : Ab K O A a) : Ab K O (K.mul (cN K n) A) (K.mul (cN K n) a) := by
  have c := B2Box.cN_nn K O h1 n
  have s1 := PolyMono.mul_le_left K O _ _ _ c ha.1
  have s2 := PolyMono.mul_le_left K O _ _ _ c ha.2
  have e : K.mul (cN K n) (K.neg A) = K.neg (K.mul (cN K n) A) := by
    generalize cN K n = k
    lib_ring
  rw [e] at s1
  exact ⟨s1, s2⟩

theorem ab_mono (a A B : R) (ha : Ab K O A a) (h : O.le A B) : Ab K O B a := by
  refine ⟨O.le_trans _ _ _ ?_ ha.1, O.le_trans _ _ _ ha.2 h⟩
  apply VThetaLo.le_of_sub_nn K O
  have q := VHPart.le_sub K O _ _ h
  have e : K.add B (K.neg A) = K.add (K.neg A) (K.neg (K.neg B)) := by lib_ring
  rw [e] at q
  exact q

/-- |a| ≤ A, 0 ≤ p ≤ P, 0 ≤ A ⇒ |a·p| ≤ A·P -/
theorem ab_mul (a A p P : R) (ha : Ab K O A a) (hA : O.le K.zero A) (p0 : O.le K.zero p) (hp : O.le p P) :
    Ab K O (K.mul A P) (K.mul a p) := by
  have s1 := O.mul_le_mul_right _ _ p ha.1 p0
  have s2 := O.mul_le_mul_right _ _ p ha.2 p0
  have e : K.mul (K.neg A) p = K.neg (K.mul A p) := by lib_ring
  rw [e] at s1
  exact ab_mono K O _ _ _ ⟨s1, s2⟩ (PolyMono.mul_le_left K O A _ _ hA hp)

/-- **the eight head terms** (255 + 247 + 219 + 163 + 93 + 37 + 9 + 1 = 1024) -/
theorem hs_abs8 (h1 : O.le K.zero K.one) (G : Nat → R) (m : Nat) (B : R) (h0 : Ab K O B (G (m + 0))) (h1' : Ab K O B (G (m + 1)))
    (h2 : Ab K O B (G (m + 2))) (h3 : Ab K O B (G (m + 3))) (h4 : Ab K O B (G (m + 4))) (h5 : Ab K O B (G (m + 5)))
    (h6 : Ab K O B (G (m + 6))) (h7 : Ab K O B (G (m + 7))) :
    Ab K O (K.mul (cN K 1024) B) (VHead8.hsum K G m) := by
  have t := fun (n : Nat) (X : R) (h : Ab K O B X) => ab_cN K O h1 n _ _ h
  have s := ab_add K O _ _ _ _ (ab_add K O _ _ _ _ (ab_add K O _ _ _ _ (ab_add K O _ _ _ _ (ab_add K O _ _ _ _
    (ab_add K O _ _ _ _ (ab_add K O _ _ _ _ (t 255 _ h0) (ab_neg K O _ _ (t 247 _ h1'))) (t 219 _ h2)) (ab_neg K O _ _ (t 163 _ h3))) (t 93 _ h4))
    (ab_neg K O _ _ (t 37 _ h5))) (t 9 _ h6)) (ab_neg K O _ _ (t 1 _ h7))
  have e : K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (cN K 255) B) (K.mul (cN K 247) B)) (K.mul (cN K 219) B))
      (K.mul (cN K 163) B)) (K.mul (cN K 93) B)) (K.mul (cN K 37) B)) (K.mul (cN K 9) B)) (K.mul (cN K 1) B) = K.mul (cN K 1024) B := by
    have c : cN K 1024 = K.add (K.add (K.add (K.add (K.add (K.add (K.add (cN K 255) (cN K 247)) (cN K 219)) (cN K 163)) (cN K 93)) (cN K 37))
        (cN K 9)) (cN K 1) := by
      rw [← SU2Char.cN_add, ← SU2Char.cN_add, ← SU2Char.cN_add, ← SU2Char.cN_add, ← SU2Char.cN_add, ← SU2Char.cN_add, ← SU2Char.cN_add]
    rw [c]
    generalize cN K 255 = a1
    generalize cN K 247 = a2
    generalize cN K 219 = a3
    generalize cN K 163 = a4
    generalize cN K 93 = a5
    generalize cN K 37 = a6
    generalize cN K 9 = a7
    generalize cN K 1 = a8
    lib_ring
  rw [e] at s
  exact s

/-! ## one term -/

theorem pw_anti (h1 : O.le K.zero K.one) (w : R) (w0 : O.le K.zero w) (w1 : O.le w K.one) (m r : Nat) :
    O.le (pwR K w (m + r)) (pwR K w m) := by
  rw [GKS.pwR_add]
  have t := PolyMono.mul_le_left K O (pwR K w m) _ _ (AreaLower.pw_nn K O w w0 h1 m) (HeatClass.pw_le_one K O w w0 w1 r)
  have e : K.mul (pwR K w m) K.one = pwR K w m := by
    generalize pwR K w m = p
    lib_ring
  rw [e] at t
  exact t

/-- **one term of the far head** -/
theorem gq_abs (h1 : O.le K.zero K.one) (p0 p1 p2 c0 c1 c2 w q : R) (w0 : O.le K.zero w) (w1 : O.le w K.one)
    (q0 : O.le K.zero q) (q1 : O.le q K.one) (n0 : O.le K.zero c0) (n1 : O.le K.zero c1) (n2 : O.le K.zero c2)
    (h0 : Ab K O c0 p0) (h1' : Ab K O c1 p1) (h2 : Ab K O c2 p2) (m r s : Nat) (hr : r ≤ s) :
    Ab K O (K.mul (K.add c0 (K.add (K.mul c1 (cN K (m + s))) (K.mul c2 (K.mul (cN K (m + s)) (cN K (m + s)))))) (pwR K w m))
      (R2aDiff.gq K (VPairRem.P3 K p0 p1 p2) w q (m + r)) := by
  have em := SU2CharExp.cN_mono K O h1 (m + r) (m + s) (Nat.add_le_add_left hr m)
  have e0 := B2Box.cN_nn K O h1 (m + r)
  have E0 := B2Box.cN_nn K O h1 (m + s)
  have ee := sq_le K O _ _ e0 em
  have P : Ab K O (K.add c0 (K.add (K.mul c1 (cN K (m + s))) (K.mul c2 (K.mul (cN K (m + s)) (cN K (m + s))))))
      (VPairRem.P3 K p0 p1 p2 (m + r)) := by
    unfold VPairRem.P3
    have t := ab_add K O _ _ _ _ h0 (ab_add K O _ _ _ _ (ab_mul K O _ _ _ _ h1' n1 e0 em)
      (ab_mul K O _ _ _ _ h2 n2 (O.mul_nonneg _ _ e0 e0) ee))
    have a1 : K.mul p0 K.one = p0 := by lib_ring
    rw [a1, K.one_mul]
    exact t
  have b0 := O.mul_nonneg _ _ (AreaLower.pw_nn K O w w0 h1 (m + r)) (AreaLower.pw_nn K O q q0 h1 ((m + r) * (m + r)))
  have b1 : O.le (K.mul (pwR K w (m + r)) (pwR K q ((m + r) * (m + r)))) (pwR K w m) := by
    have t := PolyMono.mul_le_left K O (pwR K w (m + r)) _ _ (AreaLower.pw_nn K O w w0 h1 (m + r))
      (HeatClass.pw_le_one K O q q0 q1 ((m + r) * (m + r)))
    have e : K.mul (pwR K w (m + r)) K.one = pwR K w (m + r) := by
      generalize pwR K w (m + r) = p
      lib_ring
    rw [e] at t
    exact O.le_trans _ _ _ t (pw_anti K O h1 w w0 w1 m r)
  unfold R2aDiff.gq
  exact ab_mul K O _ _ _ _ P (HeatGoodL.add_nn K O _ _ n0 (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ n1 E0)
    (O.mul_nonneg _ _ n2 (O.mul_nonneg _ _ E0 E0)))) b0 b1

/-! ## decay -/

/-- 0 ≤ a ≤ b ⇒ a^n ≤ b^n -/
theorem pwR_le (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (h : O.le a b) : ∀ n, O.le (pwR K a n) (pwR K b n)
  | 0 => O.le_refl _
  | n + 1 => O.le_trans _ _ _ (O.mul_le_mul_right _ _ a (pwR_le h1 a b ha h n) ha)
      (PolyMono.mul_le_left K O _ _ _ (AreaLower.pw_nn K O b (O.le_trans _ _ _ ha h) h1 n) h)

theorem one_le_pwR (h1 : O.le K.zero K.one) (a : R) (h : O.le K.one a) : ∀ n, O.le K.one (pwR K a n)
  | 0 => O.le_refl _
  | n + 1 => by
    have t := O.mul_le_mul_right _ _ a (one_le_pwR h1 a h n) (O.le_trans _ _ _ h1 h)
    rw [K.one_mul] at t
    exact O.le_trans _ _ _ h t

/-- (1 − x)^n·(1 + n·x) ≤ 1 -/
theorem bern1 (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg x)) n) (K.add K.one (K.mul (cN K n) x))) K.one := by
  refine Bern.bern K O h1 _ x (VHPart.le_sub K O _ _ hx1) hx ?_ n
  apply VThetaLo.le_of_sub_nn K O
  have e : K.add K.one (K.neg (K.mul (K.add K.one (K.neg x)) (K.add K.one x))) = K.mul x x := by lib_ring
  rw [e]
  exact O.mul_nonneg _ _ hx hx

/-- Z^n·c ≤ 1 for 0 ≤ c ≤ n·x -/
theorem dec (h1 : O.le K.zero K.one) (x c : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (n : Nat)
    (hc : O.le c (K.mul (cN K n) x)) : O.le (K.mul (pwR K (K.add K.one (K.neg x)) n) c) K.one := by
  have p := AreaLower.pw_nn K O _ (VHPart.le_sub K O _ _ hx1) h1 n
  have c' : O.le c (K.add K.one (K.mul (cN K n) x)) := by
    have t := O.add_le_add _ _ _ _ h1 hc
    rw [K.zero_add] at t
    exact t
  exact O.le_trans _ _ _ (PolyMono.mul_le_left K O _ _ _ p c') (bern1 K O h1 x hx hx1 n)

theorem pw_prod (h1 : O.le K.zero K.one) (p c : R) (p0 : O.le K.zero p) (c0 : O.le K.zero c) (h : O.le (K.mul p c) K.one) (k : Nat) :
    O.le (K.mul (pwR K p k) (pwR K c k)) K.one := by
  rw [← GKS2.pwR_mul K p c k]
  exact HeatClass.pw_le_one K O _ (O.mul_nonneg _ _ p0 c0) h k

theorem pw_mulexp (z : R) (n : Nat) : ∀ k, pwR K z (n * k) = pwR K (pwR K z n) k
  | 0 => rfl
  | k + 1 => by
    show pwR K z (n * k + n) = K.mul (pwR K (pwR K z n) k) (pwR K z n)
    rw [GKS.pwR_add, pw_mulexp z n k]

/-- **decay of w^m for w = (1 − x)^{2a}, m = a³·k**: w^m·(6a²)^k ≤ 1 when 3 ≤ a·(a·x) -/
theorem dec_w (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) (a k : Nat)
    (hv : O.le (cN K 3) (K.mul (cN K a) (K.mul (cN K a) x))) :
    O.le (K.mul (pwR K (pwR K (K.add K.one (K.neg x)) (2 * a)) (a * a * a * k)) (pwR K (K.mul (cN K 6) (K.mul (cN K a) (cN K a))) k)) K.one := by
  have z0 := VHPart.le_sub K O _ _ hx1
  have ca := B2Box.cN_nn K O h1 a
  have aa := O.mul_nonneg _ _ ca ca
  have c : O.le (K.mul (cN K 6) (K.mul (cN K a) (cN K a))) (K.mul (cN K (2 * a * (a * a * a))) x) := by
    have t := PolyMono.mul_le_left K O (K.mul (cN K 2) (K.mul (cN K a) (cN K a))) _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) aa) hv
    have e6 : cN K 6 = K.mul (cN K 2) (cN K 3) := SU2CharExp.cN_mul K 2 3
    rw [e6, SU2CharExp.cN_mul K (2 * a) (a * a * a), SU2CharExp.cN_mul K 2 a, SU2CharExp.cN_mul K (a * a) a, SU2CharExp.cN_mul K a a]
    generalize cN K a = p at t ⊢
    generalize cN K 2 = q at t ⊢
    generalize cN K 3 = r at t ⊢
    have e1 : K.mul (K.mul q (K.mul p p)) r = K.mul (K.mul q r) (K.mul p p) := by lib_ring
    have e2 : K.mul (K.mul q (K.mul p p)) (K.mul p (K.mul p x)) = K.mul (K.mul (K.mul q p) (K.mul (K.mul p p) p)) x := by lib_ring
    rw [e1, e2] at t
    exact t
  have d := dec K O h1 x _ hx hx1 (2 * a * (a * a * a)) c
  rw [pw_mulexp K _ (a * a * a) k, ← pw_mulexp K (K.add K.one (K.neg x)) (2 * a) (a * a * a)]
  exact pw_prod K O h1 _ _ (AreaLower.pw_nn K O _ z0 h1 _) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 6) aa) d k

end VFarHead

#print axioms VFarHead.hs_abs8
#print axioms VFarHead.gq_abs
#print axioms VFarHead.bern1
#print axioms VFarHead.dec
#print axioms VFarHead.pw_mulexp
#print axioms VFarHead.dec_w
