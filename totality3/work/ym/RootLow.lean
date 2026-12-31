/-
  ym/RootLow — T45, CL1-b3 (Band0, region of BandP, step 47m-15aj): a lower bound of the pivots of a gauge-fixed form with a mass, when the gauge is not fixed at the root.
  The links are numbered as in ym/GaugePiv: φ the values at the sites except the root, B the values on the links off the tree, A = B + dφ.  The full form is
    T(A) = c(B) + |L φ + K B|² + Σ_q (ro_q φ + kr_q B)² + μ W(φ, B),   W(φ, B) = n(B) + 2 ⟨K B, φ⟩ + ⟨L φ, φ⟩,
  on the box: c = |curl A|², the two squares are |d*A|² at the sites besides the root and at the root (r numbers q), W = |A|².
    many     ym/PivAdd.many for functions
    lk, sq0  with ψ = φ + χ, L χ = K B:  L φ + K B = L ψ and W = n(B) + ⟨L ψ, ψ⟩ − ⟨L χ, χ⟩
    low      if (ro_q φ + kr_q B)² ≤ g W, then **∏ p(T) ≤ (2 (1 + 2 g / μ))^r ∏ p(S) ∏ p(H)**, H(B) = c(B) + μ n(B) the gauge-fixed form,
             S(ψ) = |L ψ|² + Σ_q (ro_q ψ)² + μ ⟨L ψ, ψ⟩ the form of the gauge transformations with ψ = 0 at the root
  Nothing is assumed about zero modes of c, so the background may be twisted or not.  HYPOTHESIS of low: the identity for T; it is not proved here for the box.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GaugePiv

namespace RootLow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open PivAdd PivMove
open PivFun (tv Is su sur vl vl_sq vl_fc vl_mem sf ff mf)
open ModeSum (su_ext su_add su_mul su_swap su_nn)
open BoxPiv (pick pick_t pick_f fin su_spl)
open PivCat (mx sb_ad)
open GaugePiv (Lm lm_s lm_a sol tri rt rt_1 rt_2 rt_m rt_i)

theorem o1 : ratO.le ratR.zero ratR.one := GaussPos.one_nn ratR ratO

/-- 2 -/
def t2 : Q := ratR.add ratR.one ratR.one

theorem many (n : Nat) (D E : PD n) (FD FE : (Nat → Q) → Q) (hD : Is n D FD) (hE : Is n E FE) (l : List ((Nat → Q) × Q × Q))
    (hl : ∀ a, a ∈ l → ratO.le ratR.zero a.2.1 ∧ ratO.le ratR.zero a.2.2 ∧ ∀ f, ratO.le (ratR.mul (su n (fun i => ratR.mul (a.1 i) (f i))) (su n (fun i => ratR.mul (a.1 i) (f i)))) (ratR.mul a.2.2 (FD f)))
    (h : ∀ f, ratO.le (FE f) (ratR.add (FD f) (sf n f l))) : ratO.le (pd n E) (ratR.mul (ff l) (pd n D)) := by
  rw [← vl_fc n l]
  refine PivAdd.many n D E hD.1 hE.1 (vl n l) (vl_mem n _ l (fun a ha => ?_)) (fun x => ?_)
  · obtain ⟨p, q, r⟩ := hl a ha
    refine ⟨p, q, fun x => ?_⟩
    show ratO.le (ratR.mul (ev n (tv n a.1) x) (ev n (tv n a.1) x)) (ratR.mul a.2.2 (S n D x))
    rw [← sur n x, PivFun.ev_tv, hD.2]
    exact r _
  · rw [← sur n x, hD.2, hE.2, vl_sq]
    exact h _

/-! ## coefficients in two groups -/

/-- x on the numbers below b, y on the numbers b + i -/
def cj (b : Nat) (x y : Nat → Q) (i : Nat) : Q := pick (x i) (y (i - b)) (Nat.decLt i b)

theorem cj_su (a b : Nat) (x y f : Nat → Q) : su (b + a) (fun i => ratR.mul (cj b x y i) (f i)) = ratR.add (su a (fun i => ratR.mul (y i) (f (b + i)))) (su b (fun j => ratR.mul (x j) (f j))) := by
  rw [su_spl]
  have e1 : su a (fun i => ratR.mul (cj b x y (b + i)) (f (b + i))) = su a (fun i => ratR.mul (y i) (f (b + i))) := su_ext a _ _ (fun i _ => by
    have q : cj b x y (b + i) = y i := (pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right b i)) _).trans (congrArg y (sb_ad b i))
    rw [q])
  have e2 : su b (fun i => ratR.mul (cj b x y i) (f i)) = su b (fun j => ratR.mul (x j) (f j)) := su_ext b _ _ (fun i hi => by
    have q : cj b x y i = x i := pick_t _ _ hi _
    rw [q])
  rw [e1, e2]

/-- two squares for each number at the root -/
def ql (ca cb : Nat → Nat → Q) (d : Q) : Nat → List ((Nat → Q) × Q × Q)
  | 0 => []
  | q + 1 => (ca q, ratR.one, ratR.one) :: (cb q, t2, d) :: ql ca cb d q

theorem ql_mem (ca cb : Nat → Nat → Q) (d : Q) (P : (Nat → Q) × Q × Q → Prop) : ∀ r, (∀ q, q < r → P (ca q, ratR.one, ratR.one) ∧ P (cb q, t2, d)) → ∀ a, a ∈ ql ca cb d r → P a
  | 0, _, _, h => nomatch h
  | q + 1, k, a, h => by
    cases h with
    | head => exact (k q (Nat.lt_succ_self q)).1
    | tail _ h' =>
      cases h' with
      | head => exact (k q (Nat.lt_succ_self q)).2
      | tail _ h'' => exact ql_mem ca cb d P q (fun i hi => k i (Nat.lt_succ_of_lt hi)) a h''

theorem ql_sf (ca cb : Nat → Nat → Q) (d : Q) (n : Nat) (f : Nat → Q) : ∀ r, sf n f (ql ca cb d r) =
    su r (fun q => ratR.add (ratR.mul (su n (fun i => ratR.mul (ca q i) (f i))) (su n (fun i => ratR.mul (ca q i) (f i))))
      (ratR.mul t2 (ratR.mul (su n (fun i => ratR.mul (cb q i) (f i))) (su n (fun i => ratR.mul (cb q i) (f i))))))
  | 0 => rfl
  | q + 1 => by
    show ratR.add (ratR.mul ratR.one (ratR.mul (su n (fun i => ratR.mul (ca q i) (f i))) (su n (fun i => ratR.mul (ca q i) (f i)))))
      (ratR.add (ratR.mul t2 (ratR.mul (su n (fun i => ratR.mul (cb q i) (f i))) (su n (fun i => ratR.mul (cb q i) (f i))))) (sf n f (ql ca cb d q))) = ratR.add (ratR.add _ _) (su q _)
    rw [ql_sf ca cb d n f q, ratR.one_mul]
    exact (ratR.add_assoc _ _ _).symm

theorem ql_ff (ca cb : Nat → Nat → Q) (d : Q) : ∀ r, ff (ql ca cb d r) = PivGau.pc (ratR.mul t2 (ratR.add ratR.one (ratR.mul t2 d))) r
  | 0 => rfl
  | q + 1 => by
    show ratR.mul (ratR.add ratR.one (ratR.mul ratR.one ratR.one)) (ratR.mul (ratR.add ratR.one (ratR.mul t2 d)) (ff (ql ca cb d q))) = ratR.mul (ratR.mul t2 (ratR.add ratR.one (ratR.mul t2 d))) (PivGau.pc _ q)
    rw [ql_ff ca cb d q]
    generalize PivGau.pc (ratR.mul t2 (ratR.add ratR.one (ratR.mul t2 d))) q = z
    unfold t2
    lib_ring

/-! ## the shift of φ -/

section
variable (a b : Nat) (l : Nat → Nat → Q) (ls : ∀ i j, i < a → j < a → l i j = l j i) (K : Nat → Nat → Q) (k : Nat → Nat → Q) (hk : ∀ j, j < b → ∀ i, i < a → Lm a l (k j) i = K i j)

/-- K B -/
def kb (B : Nat → Q) (i : Nat) : Q := su b (fun j => ratR.mul (K i j) (B j))

/-- χ, the solution of L χ = K B -/
def ch (B : Nat → Q) (i : Nat) : Q := su b (fun j => ratR.mul (k j i) (B j))

include hk in
theorem lch (B : Nat → Q) (i : Nat) (hi : i < a) : Lm a l (ch b k B) i = kb b K B i := by
  unfold Lm ch kb
  rw [su_ext a (fun j => ratR.mul (l i j) (su b (fun j' => ratR.mul (k j' j) (B j')))) (fun j => su b (fun j' => ratR.mul (l i j) (ratR.mul (k j' j) (B j')))) (fun j _ => (su_mul _ _ _).symm), su_swap]
  refine su_ext b _ _ (fun j hj => ?_)
  rw [← hk j hj i hi, ratR.mul_comm (Lm a l (k j) i)]
  unfold Lm
  rw [← su_mul]
  exact su_ext a _ _ (fun j' _ => by lib_ring)

include hk in
/-- **L φ + K B = L ψ** -/
theorem lk (φ B : Nat → Q) (i : Nat) (hi : i < a) : ratR.add (Lm a l φ i) (kb b K B i) = Lm a l (fun i => ratR.add (φ i) (ch b k B i)) i := by
  rw [lm_a, lch a b l K k hk B i hi]

/-- the pairing -/
def ip (x y : Nat → Q) : Q := su a (fun i => ratR.mul (x i) (y i))

theorem ip_e (x x' y : Nat → Q) (h : ∀ i, i < a → x i = x' i) : ip a x y = ip a x' y := su_ext a _ _ (fun i hi => by rw [h i hi])

theorem ip_r (x y z : Nat → Q) : ip a x (fun i => ratR.add (y i) (z i)) = ratR.add (ip a x y) (ip a x z) := by
  unfold ip
  rw [← su_add]
  refine su_ext a _ _ (fun i _ => ?_)
  show ratR.mul (x i) (ratR.add (y i) (z i)) = ratR.add (ratR.mul (x i) (y i)) (ratR.mul (x i) (z i))
  lib_ring

theorem ip_l (x y z : Nat → Q) : ip a (fun i => ratR.add (x i) (y i)) z = ratR.add (ip a x z) (ip a y z) := by
  unfold ip
  rw [← su_add]
  refine su_ext a _ _ (fun i _ => ?_)
  show ratR.mul (ratR.add (x i) (y i)) (z i) = ratR.add (ratR.mul (x i) (z i)) (ratR.mul (y i) (z i))
  lib_ring

/-- |A|² without n(B) -/
def ww (φ B : Nat → Q) : Q := ratR.add (ratR.mul t2 (ip a (kb b K B) φ)) (ip a (Lm a l φ) φ)

include ls hk in
/-- **the square completed** -/
theorem sq0 (φ B : Nat → Q) : ww a b l K φ B = ratR.add (ip a (Lm a l (fun i => ratR.add (φ i) (ch b k B i))) (fun i => ratR.add (φ i) (ch b k B i))) (ratR.neg (ip a (Lm a l (ch b k B)) (ch b k B))) := by
  have e1 : ip a (Lm a l (fun i => ratR.add (φ i) (ch b k B i))) (fun i => ratR.add (φ i) (ch b k B i)) =
      ratR.add (ratR.add (ip a (Lm a l φ) φ) (ip a (Lm a l φ) (ch b k B))) (ratR.add (ip a (Lm a l (ch b k B)) φ) (ip a (Lm a l (ch b k B)) (ch b k B))) := by
    rw [ip_e a _ (fun i => ratR.add (Lm a l φ i) (Lm a l (ch b k B) i)) _ (fun i _ => lm_a a l φ (ch b k B) i), ip_l, ip_r, ip_r]
  have e2 : ip a (Lm a l φ) (ch b k B) = ip a (Lm a l (ch b k B)) φ := lm_s a l ls φ (ch b k B)
  have e3 : ip a (kb b K B) φ = ip a (Lm a l (ch b k B)) φ := ip_e a _ _ _ (fun i hi => (lch a b l K k hk B i hi).symm)
  rw [e1, e2]
  unfold ww
  rw [e3]
  generalize ip a (Lm a l (ch b k B)) φ = x
  generalize ip a (Lm a l (ch b k B)) (ch b k B) = y
  generalize ip a (Lm a l φ) φ = z
  unfold t2
  lib_ring
end

/-! ## the bound -/

section
variable (a b r : Nat) (l : Nat → Nat → Q) (ls : ∀ i j, i < a → j < a → l i j = l j i) (DL : PD a) (hL : Is a DL (fun f => su a (fun i => ratR.mul (Lm a l f i) (f i))))
  (K ro kr : Nat → Nat → Q) (cB nB : (Nat → Q) → Q) (μ μ' g : Q)

/-- the numbers at the root -/
def rq (q : Nat) (φ B : Nat → Q) : Q := ratR.add (su a (fun i => ratR.mul (ro q i) (φ i))) (su b (fun j => ratR.mul (kr q j) (B j)))

/-- the full form -/
def Tt (φ B : Nat → Q) : Q := ratR.add (ratR.add (cB B) (su a (fun i => ratR.mul (ratR.add (Lm a l φ i) (kb b K B i)) (ratR.add (Lm a l φ i) (kb b K B i)))))
  (ratR.add (su r (fun q => ratR.mul (rq a b ro kr q φ B) (rq a b ro kr q φ B))) (ratR.mul μ (ratR.add (nB B) (ww a b l K φ B))))

/-- the form of the gauge transformations -/
def Sg (ψ : Nat → Q) : Q := ratR.add (su a (fun i => ratR.mul (Lm a l ψ i) (Lm a l ψ i)))
  (ratR.add (su r (fun q => ratR.mul (su a (fun i => ratR.mul (ro q i) (ψ i))) (su a (fun i => ratR.mul (ro q i) (ψ i))))) (ratR.mul μ (ip a (Lm a l ψ) ψ)))

set_option maxHeartbeats 2000000 in
include ls hL in
/-- **the lower bound** -/
theorem low (μ0 : ratO.le ratR.zero μ) (hμ : ratR.mul μ μ' = ratR.one) (μ0' : ratO.le ratR.zero μ') (g0 : ratO.le ratR.zero g) (c0 : ∀ B, ratO.le ratR.zero (cB B))
    (hg : ∀ q, q < r → ∀ φ B, ratO.le (ratR.mul (rq a b ro kr q φ B) (rq a b ro kr q φ B)) (ratR.mul g (ratR.add (nB B) (ww a b l K φ B))))
    (DS : PD a) (hS : Is a DS (Sg a r l ro μ)) (DH : PD b) (hH : Is b DH (fun B => ratR.add (cB B) (ratR.mul μ (nB B)))) (D : PD (b + a)) (F : (Nat → Q) → Q) (hD : Is (b + a) D F) (M : Nat → Nat → Q)
    (h : ∀ f φ B : Nat → Q, (∀ i, i < a → f i = φ i) → (∀ j, j < b → f (a + j) = B j) → F (mf M f) = Tt a b r l K ro kr cB nB μ φ B) :
    ratO.le (pd (b + a) D) (ratR.mul (PivGau.pc (ratR.mul t2 (ratR.add ratR.one (ratR.mul t2 (ratR.mul g μ')))) r) (ratR.mul (pd a DS) (pd b DH))) := by
  obtain ⟨E1, a1, a2⟩ := tri (b + a) D F hD M
  obtain ⟨E2, b1, b2, b3⟩ := PivPer.all (b + a) (rt a b) (rt_m a b) (rt_i a b) E1 a1.1
  obtain ⟨k, hk⟩ := fin (fun _ => ratR.zero) (fun j g => ∀ i, i < a → Lm a l g i = K i j) b (fun j _ => sol a l ls DL hL (fun i => K i j))
  obtain ⟨EX, hX, eX⟩ := PivCat.cat a b (fun i j => k j i) DS DH _ _ hS hH
  have Lp : ∀ ψ : Nat → Q, ratO.le ratR.zero (ip a (Lm a l ψ) ψ) := fun ψ => by
    have z := s_nn a DL hL.1 (tv a ψ)
    rw [hL.2] at z
    exact z
  -- the numbers at the root in ψ and B
  have er : ∀ (q : Nat) (φ B : Nat → Q), rq a b ro kr q φ B = ratR.add (su a (fun i => ratR.mul (ro q i) (ratR.add (φ i) (ch b k B i)))) (su b (fun j => ratR.mul (ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (B j))) := fun q φ B => by
    have s1 : su a (fun i => ratR.mul (ro q i) (ratR.add (φ i) (ch b k B i))) = ratR.add (su a (fun i => ratR.mul (ro q i) (φ i))) (su a (fun i => ratR.mul (ro q i) (ch b k B i))) := by
      rw [← su_add]
      exact su_ext a _ _ (fun i _ => by lib_ring)
    have s2 : su a (fun i => ratR.mul (ro q i) (ch b k B i)) = su b (fun j => ratR.mul (su a (fun i => ratR.mul (ro q i) (k j i))) (B j)) := by
      unfold ch
      rw [su_ext a _ (fun i => su b (fun j => ratR.mul (ro q i) (ratR.mul (k j i) (B j)))) (fun i _ => (su_mul _ _ _).symm), su_swap]
      refine su_ext b _ _ (fun j _ => ?_)
      rw [ratR.mul_comm, ← su_mul]
      exact su_ext a _ _ (fun i _ => by lib_ring)
    have s3 : su b (fun j => ratR.mul (ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (B j)) =
        ratR.add (su b (fun j => ratR.mul (kr q j) (B j))) (ratR.mul (ratR.neg ratR.one) (su b (fun j => ratR.mul (su a (fun i => ratR.mul (ro q i) (k j i))) (B j)))) := by
      rw [← su_mul, ← su_add]
      exact su_ext b _ _ (fun j _ => by lib_ring)
    rw [s1, s2, s3]
    unfold rq
    generalize su b (fun j => ratR.mul (su a (fun i => ratR.mul (ro q i) (k j i))) (B j)) = z
    lib_ring
  -- the rest at the root is bounded by the mass
  have rb : ∀ q, q < r → ∀ B : Nat → Q, ratO.le (ratR.mul (su b (fun j => ratR.mul (ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (B j))) (su b (fun j => ratR.mul (ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (B j)))) (ratR.mul g (nB B)) := fun q hq B => by
    have u := hg q hq (fun i => ratR.neg (ch b k B i)) B
    have z : ∀ i, ratR.add (ratR.neg (ch b k B i)) (ch b k B i) = ratR.zero := fun i => by lib_ring
    have w1 : su a (fun i => ratR.mul (ro q i) (ratR.add (ratR.neg (ch b k B i)) (ch b k B i))) = ratR.zero := by
      rw [su_ext a _ (fun _ => ratR.zero) (fun i _ => by
        rw [z i]
        lib_ring)]
      exact ModeSum.su_zero a
    have w2 : ip a (Lm a l (fun i => ratR.add (ratR.neg (ch b k B i)) (ch b k B i))) (fun i => ratR.add (ratR.neg (ch b k B i)) (ch b k B i)) = ratR.zero := by
      unfold ip
      rw [su_ext a _ (fun _ => ratR.zero) (fun i _ => by
        show ratR.mul (Lm a l (fun i => ratR.add (ratR.neg (ch b k B i)) (ch b k B i)) i) (ratR.add (ratR.neg (ch b k B i)) (ch b k B i)) = ratR.zero
        rw [z i]
        lib_ring)]
      exact ModeSum.su_zero a
    rw [er, sq0 a b l ls K k hk, w1, w2] at u
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ u) (ratO.mul_nonneg _ _ g0 (Lp (ch b k B)))) ?_
    generalize su b (fun j => ratR.mul (ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (B j)) = x
    generalize ip a (Lm a l (ch b k B)) (ch b k B) = y
    lib_ring
  have ca := fun (q : Nat) (f : Nat → Q) => cj_su a b (fun j => su a (fun i => ratR.mul (ro q i) (k j i))) (ro q) f
  have cb := fun (q : Nat) (f : Nat → Q) => cj_su a b (fun j => ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (fun _ => ratR.zero) f
  have ca' : ∀ (q : Nat) (f : Nat → Q), su (b + a) (fun i => ratR.mul (cj b (fun j => su a (fun i => ratR.mul (ro q i) (k j i))) (ro q) i) (f i)) = su a (fun i => ratR.mul (ro q i) (mx b (fun i j => k j i) f i)) := fun q f => by
    rw [ca q f]
    have s2 : su b (fun j => ratR.mul (su a (fun i => ratR.mul (ro q i) (k j i))) (f j)) = su a (fun i => ratR.mul (ro q i) (ch b k f i)) := by
      unfold ch
      rw [su_ext a _ (fun i => su b (fun j => ratR.mul (ro q i) (ratR.mul (k j i) (f j)))) (fun i _ => (su_mul _ _ _).symm), su_swap]
      refine su_ext b _ _ (fun j _ => ?_)
      rw [ratR.mul_comm, ← su_mul]
      exact su_ext a _ _ (fun i _ => by lib_ring)
    rw [s2, ← su_add]
    refine su_ext a _ _ (fun i _ => ?_)
    show _ = ratR.mul (ro q i) (ratR.add (f (b + i)) (ch b k f i))
    lib_ring
  have cb' : ∀ (q : Nat) (f : Nat → Q), su (b + a) (fun i => ratR.mul (cj b (fun j => ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (fun _ => ratR.zero) i) (f i)) =
      su b (fun j => ratR.mul (ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (f j)) := fun q f => by
    rw [cb q f, su_ext a _ (fun _ => ratR.zero) (fun i _ => by lib_ring), ModeSum.su_zero]
    lib_ring
  have S0 : ∀ ψ, ratO.le ratR.zero (Sg a r l ro μ ψ) := fun ψ => by
    rw [← hS.2]
    exact s_nn a DS hS.1 _
  have H0 : ∀ B, ratO.le ratR.zero (ratR.add (cB B) (ratR.mul μ (nB B))) := fun B => by
    have z := s_nn b DH hH.1 (tv b B)
    rw [hH.2] at z
    exact z
  rw [← a2, ← b3, ← eX, ← ql_ff (fun q => cj b (fun j => su a (fun i => ratR.mul (ro q i) (k j i))) (ro q)) (fun q => cj b (fun j => ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (fun _ => ratR.zero)) (ratR.mul g μ') r]
  refine many (b + a) EX E2 _ (fun f => F (mf M (fun i => f (rt a b i)))) hX ⟨b1, fun f => (b2 f).trans (a1.2 _)⟩ _ (ql_mem _ _ _ _ r (fun q hq => ⟨⟨o1, o1, fun f => ?_⟩, ⟨nn_add ratR ratO _ _ o1 o1, ratO.mul_nonneg _ _ g0 μ0', fun f => ?_⟩⟩)) (fun f => ?_)
  · show ratO.le (ratR.mul (su (b + a) (fun i => ratR.mul (cj b (fun j => su a (fun i => ratR.mul (ro q i) (k j i))) (ro q) i) (f i))) (su (b + a) (fun i => ratR.mul (cj b (fun j => su a (fun i => ratR.mul (ro q i) (k j i))) (ro q) i) (f i))))
      (ratR.mul ratR.one (ratR.add (Sg a r l ro μ (mx b (fun i j => k j i) f)) (ratR.add (cB f) (ratR.mul μ (nB f)))))
    rw [ca' q f]
    have p1 := ModeSum.su_one r (fun q => ratR.mul (su a (fun i => ratR.mul (ro q i) (mx b (fun i j => k j i) f i))) (su a (fun i => ratR.mul (ro q i) (mx b (fun i j => k j i) f i)))) (fun _ _ => TwistGap.sq0 ratR ratO _) q hq
    have p2 := su_nn a (fun i => ratR.mul (Lm a l (mx b (fun i j => k j i) f) i) (Lm a l (mx b (fun i j => k j i) f) i)) (fun _ _ => TwistGap.sq0 ratR ratO _)
    have p3 := ratO.mul_nonneg _ _ μ0 (Lp (mx b (fun i j => k j i) f))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ p1) p2) (nn_add ratR ratO _ _ p3 (H0 f))) ?_
    unfold Sg
    generalize su r (fun q => ratR.mul (su a (fun i => ratR.mul (ro q i) (mx b (fun i j => k j i) f i))) (su a (fun i => ratR.mul (ro q i) (mx b (fun i j => k j i) f i)))) = x1
    generalize su a (fun i => ratR.mul (ro q i) (mx b (fun i j => k j i) f i)) = x2
    generalize su a (fun i => ratR.mul (Lm a l (mx b (fun i j => k j i) f) i) (Lm a l (mx b (fun i j => k j i) f) i)) = x3
    generalize ip a (Lm a l (mx b (fun i j => k j i) f)) (mx b (fun i j => k j i) f) = x4
    lib_ring
  · show ratO.le (ratR.mul (su (b + a) (fun i => ratR.mul (cj b (fun j => ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (fun _ => ratR.zero) i) (f i))) (su (b + a) (fun i => ratR.mul (cj b (fun j => ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (fun _ => ratR.zero) i) (f i))))
      (ratR.mul (ratR.mul g μ') (ratR.add (Sg a r l ro μ (mx b (fun i j => k j i) f)) (ratR.add (cB f) (ratR.mul μ (nB f)))))
    rw [cb' q f]
    have p1 := rb q hq f
    have p2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ g0 μ0') (nn_add ratR ratO _ _ (S0 (mx b (fun i j => k j i) f)) (c0 f))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ p1) p2) ?_
    generalize su b (fun j => ratR.mul (ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (f j)) = x
    generalize Sg a r l ro μ (mx b (fun i j => k j i) f) = s
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul g μ') (ratR.add s (cB f))) (ratR.add (ratR.mul g (ratR.mul (ratR.mul μ μ') (nB f))) (ratR.neg (ratR.mul x x)))) (by lib_ring) ?_
    rw [hμ]
    lib_ring
  · show ratO.le (F (mf M (fun i => f (rt a b i)))) (ratR.add (ratR.add (Sg a r l ro μ (mx b (fun i j => k j i) f)) (ratR.add (cB f) (ratR.mul μ (nB f)))) (sf (b + a) f (ql _ _ (ratR.mul g μ') r)))
    rw [h (fun i => f (rt a b i)) (fun i => f (b + i)) f (fun i hi => congrArg f (rt_1 a b i hi)) (fun j _ => congrArg f (rt_2 a b j)), ql_sf]
    unfold Tt
    rw [su_ext a (fun i => ratR.mul (ratR.add (Lm a l (fun i => f (b + i)) i) (kb b K f i)) (ratR.add (Lm a l (fun i => f (b + i)) i) (kb b K f i)))
      (fun i => ratR.mul (Lm a l (mx b (fun i j => k j i) f) i) (Lm a l (mx b (fun i j => k j i) f) i)) (fun i hi => by
        have e := lk a b l K k hk (fun i => f (b + i)) f i hi
        have e' : ratR.add (Lm a l (fun i => f (b + i)) i) (kb b K f i) = Lm a l (mx b (fun i j => k j i) f) i := e
        rw [e']), sq0 a b l ls K k hk]
    -- the root
    have p1 : ratO.le (su r (fun q => ratR.mul (rq a b ro kr q (fun i => f (b + i)) f) (rq a b ro kr q (fun i => f (b + i)) f)))
        (ratR.add (su r (fun q => ratR.mul (su a (fun i => ratR.mul (ro q i) (mx b (fun i j => k j i) f i))) (su a (fun i => ratR.mul (ro q i) (mx b (fun i j => k j i) f i)))))
          (su r (fun q => ratR.add (ratR.mul (su (b + a) (fun i => ratR.mul (cj b (fun j => su a (fun i => ratR.mul (ro q i) (k j i))) (ro q) i) (f i))) (su (b + a) (fun i => ratR.mul (cj b (fun j => su a (fun i => ratR.mul (ro q i) (k j i))) (ro q) i) (f i))))
            (ratR.mul t2 (ratR.mul (su (b + a) (fun i => ratR.mul (cj b (fun j => ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (fun _ => ratR.zero) i) (f i))) (su (b + a) (fun i => ratR.mul (cj b (fun j => ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (fun _ => ratR.zero) i) (f i)))))))) := by
      rw [← su_add]
      refine BoxPiv.su_le r _ _ (fun q _ => ?_)
      have e : rq a b ro kr q (fun i => f (b + i)) f = ratR.add (su a (fun i => ratR.mul (ro q i) (mx b (fun i j => k j i) f i))) (su b (fun j => ratR.mul (ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (f j))) := er q (fun i => f (b + i)) f
      rw [ca' q f, cb' q f, e]
      generalize su a (fun i => ratR.mul (ro q i) (mx b (fun i j => k j i) f i)) = x
      generalize su b (fun j => ratR.mul (ratR.add (kr q j) (ratR.neg (su a (fun i => ratR.mul (ro q i) (k j i))))) (f j)) = y
      refine of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO (ratR.add x (ratR.neg y))) ?_
      unfold t2
      lib_ring
    have p2 := ratO.mul_nonneg _ _ μ0 (Lp (ch b k f))
    have e4 : ip a (Lm a l (fun i => ratR.add (f (b + i)) (ch b k f i))) (fun i => ratR.add (f (b + i)) (ch b k f i)) = ip a (Lm a l (mx b (fun i j => k j i) f)) (mx b (fun i j => k j i) f) := rfl
    rw [e4]
    unfold Sg
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ p1) p2) ?_
    generalize su r (fun q => ratR.mul (rq a b ro kr q (fun i => f (b + i)) f) (rq a b ro kr q (fun i => f (b + i)) f)) = x1
    generalize su r (fun q => ratR.mul (su a (fun i => ratR.mul (ro q i) (mx b (fun i j => k j i) f i))) (su a (fun i => ratR.mul (ro q i) (mx b (fun i j => k j i) f i)))) = x2
    generalize su a (fun i => ratR.mul (Lm a l (mx b (fun i j => k j i) f) i) (Lm a l (mx b (fun i j => k j i) f) i)) = x4
    generalize ip a (Lm a l (mx b (fun i j => k j i) f)) (mx b (fun i j => k j i) f) = x5
    generalize ip a (Lm a l (ch b k f)) (ch b k f) = x6
    generalize su r (fun q => ratR.add (ratR.mul (su (b + a) _) (su (b + a) _)) _) = x3
    lib_ring
end

end RootLow
#print axioms RootLow.o1
#print axioms RootLow.many
#print axioms RootLow.cj_su
#print axioms RootLow.ql_mem
#print axioms RootLow.ql_sf
#print axioms RootLow.ql_ff
#print axioms RootLow.lch
#print axioms RootLow.lk
#print axioms RootLow.ip_e
#print axioms RootLow.ip_r
#print axioms RootLow.ip_l
#print axioms RootLow.sq0
#print axioms RootLow.low
