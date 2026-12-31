/-
  ym/ChiConv — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 34d): the condition PosCube.OneCub for one link is a
  condition on finitely many numbers, the integrals of the weight and of the cubed weight against the characters.
    con       (n + 1) ∫ X_n(s t) X_n(t) dt = X_n(s)
    sq        (n + 1) ∫∫ X_n(s) X_n(t) φ(s t⁻¹) = ∫ φ X_n
    rp_of     **a class functional which is nonnegative on X_0, ..., X_E is a sum of squares (Rp) on the polynomials of degree at most E**
    cls       the weights and the cubed weights of a class function are class functionals
    one_cub   **OneCub follows from 0 ≤ ∫ A(g) X_n(g³) ≤ ∫ A(g) X_n(g) for n ≤ E, A the autocorrelation of χ**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChiExp

namespace ChiConv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap PolyLoss PosCube ChiExp
open CubLink (sm_cm)
open HaarChi (two)

def nn (n : Nat) : Q := SU2Char.cN ratR (n + 1)
theorem nn0 (n : Nat) : ratO.le ratR.zero (nn n) := ratO.le_trans _ _ _ IntBox.one_nn' (ConjAvg.sN n)

/-- the character at the identity -/
theorem ch_on : ∀ n, Ch n (ratR.mul two ratR.one) = nn n ∧ Ch (n + 1) (ratR.mul two ratR.one) = nn (n + 1)
  | 0 => ⟨by
      rw [ch0]
      show ratR.one = ratR.add ratR.one ratR.zero
      lib_ring, by
      rw [ch1]
      show ratR.mul (ratR.add ratR.one ratR.one) ratR.one = ratR.add ratR.one (ratR.add ratR.one ratR.zero)
      lib_ring⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := ch_on n
    refine ⟨b, ?_⟩
    have r := ch2 (ratR.mul two ratR.one) n
    rw [a, b] at r
    have e : Ch (n + 2) (ratR.mul two ratR.one) = ratR.add (ratR.add (Ch (n + 2) (ratR.mul two ratR.one)) (nn n)) (ratR.neg (nn n)) := by
      generalize Ch (n + 2) (ratR.mul two ratR.one) = x
      generalize nn n = y
      lib_ring
    show Ch (n + 2) (ratR.mul two ratR.one) = nn (n + 2)
    rw [e, r]
    show ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) ratR.one) (ratR.add ratR.one (nn n))) (ratR.neg (nn n)) = ratR.add ratR.one (ratR.add ratR.one (nn n))
    generalize nn n = y
    lib_ring

/-- the conjugations are automorphisms -/
theorem cj_mu (h s t : Un ratR) : (unG ratR).mu (cj h s) (cj h t) = cj h ((unG ratR).mu s t) := by
  unfold cj
  rw [asU.as, asU.as s h, (unG ratR).can, asU.as s t h]

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (w1 : sm ratR w l = ratR.one)
  (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (hx : Exa w l D)

/-- the convolution of the character with itself -/
def F (n : Nat) (s : Un ratR) : Q := I ratR w l (fun t => ratR.mul (X n ((unG ratR).mu s t)) (X n t))

theorem pd_r (n : Nat) (t : Un ratR) (f : Un ratR → Q) (hf : Pd n f) : Pd n (fun s => f ((unG ratR).mu s t)) :=
  pd_le (n * 1) n (Nat.le_of_eq (Nat.mul_one n)) _ (pd_cmp n 1 f _ (pm_mu 1 0 _ _ pm_id (pm_c 0 t)) hf)
theorem pd_l (n : Nat) (t : Un ratR) (f : Un ratR → Q) (hf : Pd n f) : Pd n (fun s => f ((unG ratR).mu t s)) :=
  pd_le (n * 1) n (Nat.le_of_eq (Nat.mul_one n)) _ (pd_cmp n 1 f _ (pm_mu 0 1 _ _ (pm_c 0 t) pm_id) hf)

/-- the autocorrelation of a polynomial -/
theorem pd_au (n : Nat) (f : Un ratR → Q) (hf : Pd n f) : Pd n (au ratR (unG ratR) w l f) :=
  pd_sm n w (fun s t => ratR.mul (f ((unG ratR).mu s t)) (f t)) (fun t => pd_cg n _ _ (fun s => ratR.mul_comm _ _) (pd_sc n (f t) _ (pd_r n t f hf))) l

include hq in
/-- the autocorrelation of a class function is a class function -/
theorem au_cj (n : Nat) (hD : n * 2 ≤ D) (f : Un ratR → Q) (hf : Pd n f) (hc : ∀ h g, f (cj h g) = f g) (h s : Un ratR) :
    au ratR (unG ratR) w l f (cj h s) = au ratR (unG ratR) w l f s := by
  have p : Pd D (fun t => ratR.mul (f ((unG ratR).mu (cj h s) t)) (f t)) := pd_le (n + n) D (by
    rw [← Nat.mul_two]
    exact hD) _ (pd_mu n n _ _ (pd_l n (cj h s) f hf) hf)
  refine (I_cj w l D hq _ p h).symm.trans (I_cg ratR w l _ _ (fun t => ?_))
  show ratR.mul (f ((unG ratR).mu (cj h s) (cj h t))) (f (cj h t)) = ratR.mul (f ((unG ratR).mu s t)) (f t)
  rw [cj_mu, hc, hc]

include w1 hq hx in
/-- **the convolution** -/
theorem con (n : Nat) (hD : n * 2 ≤ D) (s : Un ratR) : ratR.mul (nn n) (F w l n s) = X n s := by
  have hD' : n + n ≤ D := by
    rw [← Nat.mul_two]
    exact hD
  have pF : Pd n (F w l n) := pd_au w l n (X n) (pd_X n)
  have cF : ∀ s, Av w l (F w l n) s = F w l n s := fun s =>
    (I_cg ratR w l _ (fun _ => F w l n s) (fun h => au_cj w l D hq n hD (X n) (pd_X n) (X_cj n) h s)).trans (I_k w l w1 _)
  have gen : ∀ s, (∀ k, k ∈ rg n → ratR.mul (I ratR w l (fun u => ratR.mul (F w l n u) (X k u))) (X k s) = ratR.mul ratR.zero (X k s)) →
      F w l n s = ratR.mul (I ratR w l (fun u => ratR.mul (F w l n u) (X n u))) (X n s) := fun s z => by
    refine (cF s).symm.trans ((exp w l D w1 hq hx n hD _ pF s).trans ?_)
    show ratR.add (ratR.mul (I ratR w l (fun u => ratR.mul (F w l n u) (X n u))) (X n s)) (sm ratR (fun k => ratR.mul (I ratR w l (fun u => ratR.mul (F w l n u) (X k u))) (X k s)) (rg n)) = _
    rw [sm_cm _ _ (rg n) z, sm_sc]
    generalize sm ratR (fun k => X k s) (rg n) = x
    generalize ratR.mul (I ratR w l (fun u => ratR.mul (F w l n u) (X n u))) (X n s) = y
    lib_ring
  have zz : ∀ k, k ∈ rg n → I ratR w l (fun u => ratR.mul (F w l n u) (X k u)) = ratR.zero := fun k hk => by
    have hk' := rg_lt n k hk
    have e1 : ∀ u, ratR.mul (F w l n u) (X k u) = I ratR w l (fun t => ratR.mul (X n t) (ratR.mul (X k u) (X n ((unG ratR).mu u t)))) := fun u => by
      rw [ratR.mul_comm]
      refine (I_c ratR w l (X k u) _).symm.trans (I_cg ratR w l _ _ (fun t => ?_))
      generalize X k u = x
      generalize X n t = y
      generalize X n ((unG ratR).mu u t) = v
      lib_ring
    refine (I_cg ratR w l _ _ e1).trans ((I_sw ratR w l (fun u t => ratR.mul (X n t) (ratR.mul (X k u) (X n ((unG ratR).mu u t))))).trans ?_)
    refine (I_cg ratR w l _ (fun _ => ratR.zero) (fun t => ?_)).trans (I_k w l w1 _)
    refine (I_c ratR w l (X n t) (fun u => ratR.mul (X k u) (X n ((unG ratR).mu u t)))).trans ?_
    have e2 : I ratR w l (fun u => ratR.mul (X k u) (X n ((unG ratR).mu u t))) = ratR.zero := by
      have pk := pd_r k ((unG ratR).iv t) (X k) (pd_X k)
      refine Eq.trans ?_ (low w l D w1 hq hx k n hk' hD (fun r => X k ((unG ratR).mu r ((unG ratR).iv t))) pk)
      refine Eq.trans (I_cg ratR w l _ _ (fun u => ?_)) ((hq _ (pd_le (k + n) D (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hk') n) hD') _ (pd_mu k n _ _ pk (pd_X n)))).1 t)
      show _ = ratR.mul (X k ((unG ratR).mu ((unG ratR).mu u t) ((unG ratR).iv t))) (X n ((unG ratR).mu u t))
      rw [PairCube.rat (unG ratR) asU u t]
    rw [e2]
    generalize X n t = x
    lib_ring
  have o := gen (unG ratR).on (fun k hk => by rw [zz k hk])
  have o1 : F w l n (unG ratR).on = ratR.one := by
    refine (I_cg ratR w l _ _ (fun t => ?_)).trans ((orX w l D hx n n hD').trans (δ1 n))
    rw [asU.lo]
  have o2 : X n (unG ratR).on = nn n := (ch_on n).1
  rw [o1, o2] at o
  rw [gen s (fun k hk => by rw [zz k hk])]
  generalize I ratR w l (fun u => ratR.mul (F w l n u) (X n u)) = c at o ⊢
  generalize X n s = x
  have q : ratR.mul (nn n) (ratR.mul c x) = ratR.mul (ratR.mul c (nn n)) x := by
    generalize nn n = y
    lib_ring
  rw [q, ← o, ratR.one_mul]

/-- the square of the sum of squares -/
def S2 (n : Nat) (φ : Un ratR → Q) : Q := I ratR w l (fun s => I ratR w l (fun t => ratR.mul (ratR.mul (X n s) (X n t)) (φ ((unG ratR).mu s ((unG ratR).iv t)))))

include w1 hq hx in
/-- **a square against φ** -/
theorem sq (E n : Nat) (hn : n ≤ E) (hD : E * 2 ≤ D) (φ : Un ratR → Q) (hφ : Pd E φ) : ratR.mul (nn n) (S2 w l n φ) = I ratR w l (fun u => ratR.mul (φ u) (X n u)) := by
  have e1 : S2 w l n φ = I ratR w l (fun u => ratR.mul (φ u) (F w l n u)) := by
    have a : ∀ t, I ratR w l (fun s => ratR.mul (ratR.mul (X n s) (X n t)) (φ ((unG ratR).mu s ((unG ratR).iv t)))) =
        I ratR w l (fun u => ratR.mul (φ u) (ratR.mul (X n ((unG ratR).mu u t)) (X n t))) := fun t => by
      have p : Pd D (fun s => ratR.mul (ratR.mul (X n s) (X n t)) (φ ((unG ratR).mu s ((unG ratR).iv t)))) :=
        pd_le (n + E) D (Nat.le_trans (Nat.add_le_add_right hn E) (by
          rw [← Nat.mul_two]
          exact hD)) _ (pd_mu n E _ _ (pd_cg n _ _ (fun s => ratR.mul_comm _ _) (pd_sc n (X n t) _ (pd_X n))) (pd_r E _ φ hφ))
      refine ((hq _ p).1 t).symm.trans (I_cg ratR w l _ _ (fun u => ?_))
      show ratR.mul (ratR.mul (X n ((unG ratR).mu u t)) (X n t)) (φ ((unG ratR).mu ((unG ratR).mu u t) ((unG ratR).iv t))) = _
      rw [PairCube.rat (unG ratR) asU u t]
      exact ratR.mul_comm _ _
    refine (I_sw ratR w l (fun s t => ratR.mul (ratR.mul (X n s) (X n t)) (φ ((unG ratR).mu s ((unG ratR).iv t))))).trans ?_
    refine (I_cg ratR w l _ _ a).trans ((I_sw ratR w l (fun t u => ratR.mul (φ u) (ratR.mul (X n ((unG ratR).mu u t)) (X n t)))).trans ?_)
    exact I_cg ratR w l _ _ (fun u => I_c ratR w l (φ u) _)
  rw [e1]
  refine (I_c ratR w l (nn n) _).symm.trans (I_cg ratR w l _ _ (fun u => ?_))
  rw [← con w l D w1 hq hx n (Nat.le_trans (Nat.mul_le_mul_right 2 hn) hD) u]
  generalize nn n = x
  generalize φ u = y
  generalize F w l n u = z
  lib_ring

/-- the value at n ≤ E, and 0 for the others -/
def cut (E : Nat) (v : Nat → Q) (n : Nat) : Q := match Nat.decLe n E with
  | isTrue _ => v n
  | isFalse _ => ratR.zero
theorem cut_eq (E : Nat) (v : Nat → Q) (n : Nat) (h : n ≤ E) : cut E v n = v n := by
  unfold cut
  cases Nat.decLe n E with
  | isTrue _ => rfl
  | isFalse k => exact absurd h k
theorem cut_nn (E : Nat) (v : Nat → Q) (h : ∀ n, n ≤ E → ratO.le ratR.zero (v n)) (n : Nat) : ratO.le ratR.zero (cut E v n) := by
  unfold cut
  cases Nat.decLe n E with
  | isTrue k => exact h n k
  | isFalse _ => exact ratO.le_refl _

include w1 hq hx in
/-- **a class functional which is nonnegative on the characters is a sum of squares** -/
theorem rp_of (E : Nat) (hD : E * 2 ≤ D) (L : List (Q × Un ratR)) (hc : ∀ φ, Pd E φ → ev L φ = ev L (Av w l φ)) (h0 : ∀ n, n ≤ E → ratO.le ratR.zero (ev L (X n))) : Rp w l E L := by
  refine ⟨Nat, rg (E + 1), fun n => ratR.mul (nn n) (cut E (fun n => ev L (X n)) n), X, fun n => ratO.mul_nonneg _ _ (nn0 n) (cut_nn E _ h0 n), fun φ hφ => ?_⟩
  refine (hc φ hφ).trans ((ev_cg L _ _ (exp w l D w1 hq hx E hD φ hφ)).trans ?_)
  refine (ev_I (fun n => I ratR w l (fun u => ratR.mul (φ u) (X n u))) (rg (E + 1)) L (fun g n => X n g)).trans (sm_cm _ _ _ (fun n hn => ?_))
  have hn' : n ≤ E := Nat.le_of_lt_succ (rg_lt _ n hn)
  show ratR.mul (I ratR w l (fun u => ratR.mul (φ u) (X n u))) (ev L (X n)) = ratR.mul (ratR.mul (nn n) (cut E (fun n => ev L (X n)) n)) (S2 w l n φ)
  rw [cut_eq E _ n hn', ← sq w l D w1 hq hx E n hn' hD φ hφ]
  generalize nn n = x
  generalize S2 w l n φ = y
  generalize ev L (X n) = z
  lib_ring

/-! ## the weights -/

theorem ev_w (A : Un ratR → Q) (κ : Un ratR → Un ratR) (s : Q) (φ : Un ratR → Q) : ev (cb (fun g => ratR.mul (w g) (A g)) κ l s) φ = ratR.mul s (I ratR w l (fun g => ratR.mul (A g) (φ (κ g)))) := by
  rw [ev_cb]
  refine congrArg (ratR.mul s) (sm_cg ratR _ _ (fun g => ?_) l)
  exact ratR.mul_assoc _ _ _

include w1 hq in
/-- **a class functional** -/
theorem cls (A : Un ratR → Q) (κ : Un ratR → Un ratR) (s : Q) (hA : ∀ h g, A (cj h g) = A g) (hκ : ∀ h g, κ (cj h g) = cj h (κ g)) (φ : Un ratR → Q)
    (p : Pd D (fun g => ratR.mul (A g) (φ (κ g)))) : ev (cb (fun g => ratR.mul (w g) (A g)) κ l s) φ = ev (cb (fun g => ratR.mul (w g) (A g)) κ l s) (Av w l φ) := by
  rw [ev_w, ev_w]
  refine congrArg (ratR.mul s) ?_
  have e : ∀ g, ratR.mul (A g) (Av w l φ (κ g)) = I ratR w l (fun h => ratR.mul (A (cj h g)) (φ (κ (cj h g)))) := fun g => by
    refine (I_c ratR w l (A g) _).symm.trans (I_cg ratR w l _ _ (fun h => ?_))
    rw [hA, hκ]
  refine Eq.symm ((I_cg ratR w l _ _ e).trans ((I_sw ratR w l (fun g h => ratR.mul (A (cj h g)) (φ (κ (cj h g))))).trans ?_))
  exact (I_cg ratR w l _ _ (fun h => I_cj w l D hq _ p h)).trans (I_k w l w1 _)

theorem cu_cj (h g : Un ratR) : cu (cj h g) = cj h (cu g) := by
  unfold cu
  rw [cj_mu, cj_mu]
theorem pm_cu : Pm 3 cu := pm_mu 1 2 _ _ pm_id (pm_mu 1 1 _ _ pm_id pm_id)

theorem ev_app {A : Type} (L M : List (Q × A)) (f : A → Q) : ev (L ++ M) f = ratR.add (ev L f) (ev M f) := sm_app ratR _ M L

include w1 hq hx in
/-- **one link from finitely many numbers** -/
theorem one_cub (χ : Nat → Un ratR → Q) (a E i : Nat) (hD : a + E * 3 ≤ D) (ha : a * 2 ≤ D) (pχ : Pd a (χ i)) (hc : ∀ h g, χ i (cj h g) = χ i g)
    (h : ∀ n, n ≤ E → ratO.le ratR.zero (I ratR w l (fun g => ratR.mul (au ratR (unG ratR) w l (χ i) g) (X n (cu g)))) ∧
      ratO.le (I ratR w l (fun g => ratR.mul (au ratR (unG ratR) w l (χ i) g) (X n (cu g)))) (I ratR w l (fun g => ratR.mul (au ratR (unG ratR) w l (χ i) g) (X n g)))) :
    OneCub w l χ E i := by
  have hE : E * 2 ≤ D := Nat.le_trans (Nat.mul_le_mul_left E (by decide)) (Nat.le_trans (Nat.le_add_left (E * 3) a) hD)
  have pA := pd_au w l a (χ i) pχ
  have cA := au_cj w l D hq a ha (χ i) pχ hc
  have p3 : ∀ φ, Pd E φ → Pd D (fun g => ratR.mul (au ratR (unG ratR) w l (χ i) g) (φ (cu g))) := fun φ hφ => pd_le (a + E * 3) D hD _ (pd_mu a (E * 3) _ _ pA (pd_cmp E 3 φ cu pm_cu hφ))
  have p1 : ∀ φ, Pd E φ → Pd D (fun g => ratR.mul (au ratR (unG ratR) w l (χ i) g) (φ g)) := fun φ hφ => pd_le (a + E) D (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right E (by decide)) a) hD) _ (pd_mu a E _ _ pA hφ)
  have c3 : ∀ s φ, Pd E φ → ev (cb (b1 w l χ i) cu l s) φ = ev (cb (b1 w l χ i) cu l s) (Av w l φ) := fun s φ hφ => cls w l D w1 hq _ cu s cA cu_cj φ (p3 φ hφ)
  have c1 : ∀ s φ, Pd E φ → ev (cb (b1 w l χ i) (fun g => g) l s) φ = ev (cb (b1 w l χ i) (fun g => g) l s) (Av w l φ) := fun s φ hφ => cls w l D w1 hq _ (fun g => g) s cA (fun _ _ => rfl) φ (p1 φ hφ)
  constructor
  · refine rp_of w l D w1 hq hx E hE _ (c3 _) (fun n hn => ?_)
    show ratO.le ratR.zero (ev (cb (fun g => ratR.mul (w g) (au ratR (unG ratR) w l (χ i) g)) cu l ratR.one) (X n))
    rw [ev_w, ratR.one_mul]
    exact (h n hn).1
  · refine rp_of w l D w1 hq hx E hE _ (fun φ hφ => ?_) (fun n hn => ?_)
    · rw [ev_app, ev_app, ← c1 _ φ hφ, ← c3 _ φ hφ]
    · rw [ev_app]
      show ratO.le ratR.zero (ratR.add (ev (cb (fun g => ratR.mul (w g) (au ratR (unG ratR) w l (χ i) g)) (fun g => g) l ratR.one) (X n)) (ev (cb (fun g => ratR.mul (w g) (au ratR (unG ratR) w l (χ i) g)) cu l (ratR.neg ratR.one)) (X n)))
      rw [ev_w, ev_w]
      refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ (h n hn).2) ?_
      generalize I ratR w l (fun g => ratR.mul (au ratR (unG ratR) w l (χ i) g) (X n (cu g))) = x
      generalize I ratR w l (fun g => ratR.mul (au ratR (unG ratR) w l (χ i) g) (X n g)) = y
      lib_ring
end

end ChiConv

#print axioms ChiConv.ch_on
#print axioms ChiConv.cj_mu
#print axioms ChiConv.au_cj
#print axioms ChiConv.con
#print axioms ChiConv.sq
#print axioms ChiConv.rp_of
#print axioms ChiConv.cls
#print axioms ChiConv.one_cub
