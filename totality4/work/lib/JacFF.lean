/-
  lib/JacFF.lean — T46 shared library (G1835–G1839): Jacobi sums of the ℓ-th power residue character over a finite field
  (LibKumTower.FFData, |K^×| = ℓE, ℓ = n + 2), J(a, b) := Σ_x (x^E)^a ((1 − x)^E)^b.

    sum_neg_x       Σ_x f(−x) = Σ_x f(x);   sum_shift  Σ_x f(x + c) = Σ_x f(x)
    jac_symm        J(a, b) = J(b, a)
    jac_inv         ℓ ∤ a, a + b = ℓc ⇒ J(a, b) = −(−1)^(Ea)      (x ↦ x/(1 − x))
    jac_inv_odd     ℓ odd ⇒ J(a, b) = −1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymCharTriv
import lib.CubeShift
import lib.SymExp

namespace LibJacFF
open DetChain LibRing LibMod LibKumTower LibKumUnits LibSum LibLegSum

variable {T : Type} (G : FFData T)

theorem sum_neg_x (f : T → T) : sum (toSemi G.K) (fun x => f (G.K.neg x)) G.els = sum (toSemi G.K) f G.els := by
  letI := G.dec
  exact reindex_bij (toSemi G.K) G.els (fun z => LibFFSum.onehot_dist_K G.K z G.els G.dist (G.comp z)) (fun x => G.K.neg x) (fun x => G.K.neg x)
    (fun x => by lib_ring) (fun x => by lib_ring) f

theorem sum_shift (c : T) (f : T → T) : sum (toSemi G.K) (fun x => f (G.K.add x c)) G.els = sum (toSemi G.K) f G.els := by
  letI := G.dec; exact LibCubeShift.sum_add_c G.K G.els G.dist G.comp c f

/-- J(a, b) -/
def jac (E a b : Nat) : T :=
  sum (toSemi G.K) (fun x => G.K.mul (pw G.K (pw G.K x E) a) (pw G.K (pw G.K (G.K.add G.K.one (G.K.neg x)) E) b)) G.els

theorem jac_symm (E a b : Nat) : jac G E a b = jac G E b a := by
  letI := G.dec
  have h := reindex_bij (toSemi G.K) G.els (fun z => LibFFSum.onehot_dist_K G.K z G.els G.dist (G.comp z))
    (fun x => G.K.add G.K.one (G.K.neg x)) (fun x => G.K.add G.K.one (G.K.neg x)) (fun x => by lib_ring) (fun x => by lib_ring)
    (fun y => G.K.mul (pw G.K (pw G.K y E) b) (pw G.K (pw G.K (G.K.add G.K.one (G.K.neg y)) E) a))
  show _ = sum (toSemi G.K) (fun y => G.K.mul (pw G.K (pw G.K y E) b) (pw G.K (pw G.K (G.K.add G.K.one (G.K.neg y)) E) a)) G.els
  rw [← h]
  refine sum_ext_mem (toSemi G.K) _ _ G.els (fun x _ => ?_)
  show _ = G.K.mul (pw G.K (pw G.K (G.K.add G.K.one (G.K.neg x)) E) b)
      (pw G.K (pw G.K (G.K.add G.K.one (G.K.neg (G.K.add G.K.one (G.K.neg x)))) E) a)
  rw [show G.K.add G.K.one (G.K.neg (G.K.add G.K.one (G.K.neg x))) = x by lib_ring]
  generalize pw G.K (pw G.K (G.K.add G.K.one (G.K.neg x)) E) b = u; generalize pw G.K (pw G.K x E) a = v; lib_ring

variable (n E : Nat) (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E)

theorem inv_uniq (N : Nat) (u v : T) (hu : G.K.mul u (pw G.K u N) = G.K.one) (h : G.K.mul u v = G.K.one) :
    pw G.K u N = v := by
  have : pw G.K u N = G.K.mul (pw G.K u N) (G.K.mul u v) := by rw [h]; lib_ring
  rw [this, show G.K.mul (pw G.K u N) (G.K.mul u v) = G.K.mul (G.K.mul u (pw G.K u N)) v by lib_ring, hu]; lib_ring

include hU in
/-- **J(a, b) = −χ^a(−1) when a + b ≡ 0 (mod ℓ), ℓ ∤ a.** -/
theorem jac_inv (a b c : Nat) (ha : ¬ ∃ d, a = (n + 2) * d) (hab : a + b = (n + 2) * c) :
    jac G E a b = G.K.neg (pw G.K (pw G.K (G.K.neg G.K.one) E) a) := by
  letI := G.dec
  obtain ⟨N, hN, hfer⟩ := LibSymCharSum.units_pred G n E hU
  let K := G.K
  let inv : T → T := fun x => pw K x N
  have hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one := fun x hx => by
    rw [← hfer x hx]; show K.mul x (pw K x N) = K.mul (pw K x N) x; lib_ring
  have huniq : ∀ u v, K.mul u v = K.one → inv u = v := fun u v h => by
    have hu0 : u ≠ K.zero := fun h0 => G.one_ne (by rw [← h, h0]; lib_ring)
    exact inv_uniq G N u v (hinv u hu0) h
  let σ : T → T := fun x => cond (decide (x = K.one)) (K.neg K.one) (K.mul x (inv (K.add K.one (K.neg x))))
  let τ : T → T := fun y => cond (decide (y = K.neg K.one)) K.one (K.mul y (inv (K.add K.one y)))
  have hσ1 : σ K.one = K.neg K.one := by show cond (decide (K.one = K.one)) _ _ = _; rw [decide_eq_true rfl]; rfl
  have hτ1 : τ (K.neg K.one) = K.one := by show cond (decide (K.neg K.one = K.neg K.one)) _ _ = _; rw [decide_eq_true rfl]; rfl
  -- x ≠ 1 case data
  have hσx : ∀ x, x ≠ K.one → σ x = K.mul x (inv (K.add K.one (K.neg x))) := fun x hx => by
    show cond (decide (x = K.one)) _ _ = _; rw [decide_eq_false hx]; rfl
  have hτy : ∀ y, y ≠ K.neg K.one → τ y = K.mul y (inv (K.add K.one y)) := fun y hy => by
    show cond (decide (y = K.neg K.one)) _ _ = _; rw [decide_eq_false hy]; rfl
  have hd0 : ∀ x, x ≠ K.one → K.add K.one (K.neg x) ≠ K.zero := fun x hx h => hx (by
    rw [show x = K.add K.one (K.neg (K.add K.one (K.neg x))) by lib_ring, h]; lib_ring)
  have hs0 : ∀ y, y ≠ K.neg K.one → K.add K.one y ≠ K.zero := fun y hy h => hy (by
    rw [show y = K.add (K.add K.one y) (K.neg K.one) by lib_ring, h]; lib_ring)
  have hτσ : ∀ x, τ (σ x) = x := fun x => by
    cases hx : decide (x = K.one) with
    | true => rw [of_decide_eq_true hx, hσ1, hτ1]
    | false =>
      have hx1 := of_decide_eq_false hx
      obtain ⟨e, he⟩ : ∃ e, inv (K.add K.one (K.neg x)) = e := ⟨_, rfl⟩
      have hde : K.mul (K.add K.one (K.neg x)) e = K.one := by rw [← he]; exact hinv _ (hd0 x hx1)
      have hσe : σ x = K.mul x e := by rw [hσx x hx1, he]
      have h1 : K.add K.one (K.mul x e) = e := by
        have : K.add (K.mul (K.add K.one (K.neg x)) e) (K.mul x e) = e := by lib_ring
        rw [hde] at this; exact this
      have hne : K.mul x e ≠ K.neg K.one := fun h => G.one_ne (by
        rw [h] at h1
        have e0 : e = K.zero := by rw [← h1]; lib_ring
        rw [← hde, e0]; lib_ring)
      rw [hσe, hτy _ hne, h1, huniq e (K.add K.one (K.neg x)) (by rw [K.mul_comm]; exact hde)]
      rw [show K.mul (K.mul x e) (K.add K.one (K.neg x)) = K.mul x (K.mul (K.add K.one (K.neg x)) e) by lib_ring, hde]; lib_ring
  have hστ : ∀ y, σ (τ y) = y := fun y => by
    cases hy : decide (y = K.neg K.one) with
    | true => rw [of_decide_eq_true hy, hτ1, hσ1]
    | false =>
      have hy1 := of_decide_eq_false hy
      obtain ⟨f, hf⟩ : ∃ f, inv (K.add K.one y) = f := ⟨_, rfl⟩
      have hsf : K.mul (K.add K.one y) f = K.one := by rw [← hf]; exact hinv _ (hs0 y hy1)
      have hτf : τ y = K.mul y f := by rw [hτy y hy1, hf]
      have h1 : K.add K.one (K.neg (K.mul y f)) = f := by
        have : K.add (K.mul (K.add K.one y) f) (K.neg (K.mul y f)) = f := by lib_ring
        rw [hsf] at this; exact this
      have hne : K.mul y f ≠ K.one := fun h => G.one_ne (by
        rw [h] at h1
        have f0 : f = K.zero := by rw [← h1]; lib_ring
        rw [← hsf, f0]; lib_ring)
      rw [hτf, hσx _ hne, h1, huniq f (K.add K.one y) (by rw [K.mul_comm]; exact hsf)]
      rw [show K.mul (K.mul y f) (K.add K.one y) = K.mul y (K.mul (K.add K.one y) f) by lib_ring, hsf]; lib_ring
  have hE0 : 0 < E := by
    cases E with
    | zero => rw [hU] at hN; exact Nat.noConfusion hN
    | succ e => exact Nat.succ_pos e
  have hb0 : 0 < b := by
    cases b with
    | zero => exact absurd ⟨c, hab⟩ ha
    | succ b' => exact Nat.succ_pos b'
  have hzp : ∀ k, 0 < k → pw K K.zero k = K.zero := fun k hk => by
    cases k with
    | zero => exact absurd hk (Nat.lt_irrefl 0)
    | succ k' => show K.mul (pw K K.zero k') K.zero = K.zero; generalize pw K K.zero k' = u; lib_ring
  have hNE : (n + 2) * E = N + 1 := hU.symm.trans hN
  let χa : T → T := fun y => pw K (pw K y E) a
  have hterm : ∀ x, K.mul (χa x) (pw K (pw K (K.add K.one (K.neg x)) E) b)
      = K.add (χa (σ x)) (K.neg (K.mul (indK (toSemi K) (decide (x = K.one))) (χa (K.neg K.one)))) := fun x => by
    cases hx : decide (x = K.one) with
    | true =>
      have h1 := of_decide_eq_true hx
      rw [h1, hσ1, show K.add K.one (K.neg K.one) = K.zero by lib_ring, hzp E hE0, hzp b hb0]
      show _ = K.add _ (K.neg (K.mul K.one _))
      generalize χa K.one = u; generalize χa (K.neg K.one) = v; lib_ring
    | false =>
      have hx1 := of_decide_eq_false hx
      obtain ⟨e, he⟩ : ∃ e, inv (K.add K.one (K.neg x)) = e := ⟨_, rfl⟩
      have hde : K.mul (K.add K.one (K.neg x)) e = K.one := by rw [← he]; exact hinv _ (hd0 x hx1)
      rw [hσx x hx1, he]
      show _ = K.add _ (K.neg (K.mul K.zero _))
      have hd1 : pw K (pw K (K.add K.one (K.neg x)) E) (a + b) = K.one := by
        rw [← LibEuler.pw_mul_r, hab, show E * ((n + 2) * c) = (n + 2) * E * c by lib_nat, hNE, LibEuler.pw_mul_r,
          hfer _ (hd0 x hx1)]
        exact LibFermat.pw_one K c
      have hde' : K.mul (pw K (pw K (K.add K.one (K.neg x)) E) a) (pw K (pw K e E) a) = K.one := by
        rw [← LibEuler.mul_pw_r, ← LibEuler.mul_pw_r, hde, LibFermat.pw_one, LibFermat.pw_one]
      have key : pw K (pw K (K.add K.one (K.neg x)) E) b = pw K (pw K e E) a := by
        have : pw K (pw K (K.add K.one (K.neg x)) E) b
            = K.mul (pw K (pw K (K.add K.one (K.neg x)) E) b)
                (K.mul (pw K (pw K (K.add K.one (K.neg x)) E) a) (pw K (pw K e E) a)) := by rw [hde']; lib_ring
        rw [this, show K.mul (pw K (pw K (K.add K.one (K.neg x)) E) b)
              (K.mul (pw K (pw K (K.add K.one (K.neg x)) E) a) (pw K (pw K e E) a))
            = K.mul (K.mul (pw K (pw K (K.add K.one (K.neg x)) E) a) (pw K (pw K (K.add K.one (K.neg x)) E) b))
              (pw K (pw K e E) a) by lib_ring, ← LibEuler.pw_add_r, hd1]; lib_ring
      show K.mul (pw K (pw K x E) a) (pw K (pw K (K.add K.one (K.neg x)) E) b) = K.add (pw K (pw K (K.mul x e) E) a) _
      rw [key, LibEuler.mul_pw_r, LibEuler.mul_pw_r]
      generalize pw K (pw K x E) a = u; generalize pw K (pw K e E) a = v
      generalize pw K (pw K (K.neg K.one) E) a = w; lib_ring
  unfold jac
  rw [sum_ext (toSemi K) _ _ hterm G.els]
  refine (sum_add (toSemi K) (fun x => χa (σ x))
    (fun x => K.neg (K.mul (indK (toSemi K) (decide (x = K.one))) (χa (K.neg K.one)))) G.els).trans ?_
  rw [sum_neg K (fun x => K.mul (indK (toSemi K) (decide (x = K.one))) (χa (K.neg K.one))) G.els]
  have hs1 : sum (toSemi K) (fun x => χa (σ x)) G.els = sum (toSemi K) χa G.els :=
    reindex_bij (toSemi K) G.els (fun z => LibFFSum.onehot_dist_K G.K z G.els G.dist (G.comp z)) σ τ hστ hτσ χa
  have hs2 : sum (toSemi K) χa G.els = K.zero := LibSymCharSum.sym_char_gen G n E hU a ha
  have hs3 : sum (toSemi K) (fun x => K.mul (indK (toSemi K) (decide (x = K.one))) (χa (K.neg K.one))) G.els = χa (K.neg K.one) :=
    pickK (toSemi K) G.els K.one (LibFFSum.onehot_dist_K G.K K.one G.els G.dist (G.comp K.one)) (fun _ => χa (K.neg K.one))
  rw [hs1, hs2, hs3]
  show K.add K.zero (K.neg (χa (K.neg K.one))) = K.neg (χa (K.neg K.one))
  generalize χa (K.neg K.one) = u; lib_ring

include hU in
/-- **ℓ odd: J(a, b) = −1.** -/
theorem jac_inv_odd (r : Nat) (hr : n + 2 = 2 * r + 1) (a b c : Nat) (ha : ¬ ∃ d, a = (n + 2) * d) (hab : a + b = (n + 2) * c) :
    jac G E a b = G.K.neg G.K.one := by
  rw [jac_inv G n E hU a b c ha hab, LibSymExp.sym_neg_one G n E hU r hr, LibFermat.pw_one]

end LibJacFF

#print axioms LibJacFF.sum_neg_x
#print axioms LibJacFF.sum_shift
#print axioms LibJacFF.jac_symm
#print axioms LibJacFF.inv_uniq
#print axioms LibJacFF.jac_inv
#print axioms LibJacFF.jac_inv_odd
