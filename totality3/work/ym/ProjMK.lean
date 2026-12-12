/-
  ym/ProjMK — T45, B1q middle range, Taylor-model route step 1: the Migdal step without division.

    cgP a b L        unnormalised Clebsch–Gordan products (c_n(a, b))_{n<L}
    Wm L v           decM(cgP(cgP v v, cgP v v)): a polynomial map of degree 16
    nprod_eq         nprod a b = c₀(a,b)⁻¹ · cgP a b
    Wm_scale         Wm(c·v) = c¹⁶ · Wm(v)
    mk_proj          mk L a = κ · Wm(V) for every nonzero multiple V of 1 :: a  (some κ)
  So the iterated Migdal flow can be run on unnormalised vectors rescaled by any positive constants, and cone
  membership is checked by polynomial inequalities: no inverse inside the chain (Taylor-model certificates).
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Projective

namespace ProjMK

open YMChain LinkIntegral SU2Char MigdalCone Projective

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

def cgP (a b : List R) (L : Nat) : List R := lmap (fun n => cgc K a b n) 0 L

theorem lmap_mul (c : R) (f : Nat → R) : ∀ m L, lmap (fun n => K.mul c (f n)) m L = scaleL K c (lmap f m L)
  | _, 0 => rfl
  | m, L + 1 => by
    show K.mul c (f m) :: lmap (fun n => K.mul c (f n)) (m + 1) L = K.mul c (f m) :: scaleL K c (lmap f (m + 1) L)
    rw [lmap_mul c f (m + 1) L]

theorem nprod_eq (a b : List R) (L : Nat) : nprod K O F a b L = scaleL K (F.inv (cgc K a b 0)) (cgP K a b L) := by
  show lmap _ 0 L = scaleL K _ (lmap (fun n => cgc K a b n) 0 L)
  rw [← lmap_mul]
  exact lmap_ext _ _ (fun n => K.mul_comm _ _) 0 L

theorem cgP_scale (s s' : R) (a b : List R) (L : Nat) :
    cgP K (scaleL K s a) (scaleL K s' b) L = scaleL K (K.mul s s') (cgP K a b L) := by
  show lmap _ 0 L = scaleL K _ (lmap (fun n => cgc K a b n) 0 L)
  rw [← lmap_mul]
  exact lmap_ext _ _ (fun n => cgc_scale K s s' a b n) 0 L

def Wm (L : Nat) (v : List R) : List R :=
  decM K O F 0 (cgP K (cgP K v v (L + 1)) (cgP K v v (L + 1)) (L + 1))

theorem Wm_scale (c : R) (v : List R) (L : Nat) : Wm K O F L (scaleL K c v) = scaleL K (pwR K c 16) (Wm K O F L v) := by
  show decM K O F 0 (cgP K (cgP K (scaleL K c v) (scaleL K c v) (L + 1)) (cgP K (scaleL K c v) (scaleL K c v) (L + 1)) (L + 1)) = _
  rw [cgP_scale, cgP_scale, decM_scale]
  show scaleL K (pwR K (K.mul (K.mul c c) (K.mul c c)) 4) _ = _
  congr 1
  have h4 : K.mul (K.mul c c) (K.mul c c) = pwR K c 4 := by
    show _ = K.mul (K.mul (K.mul (K.mul K.one c) c) c) c; lib_ring
  rw [h4, Migdal.pw_pw]

theorem scale_scaleL (s t : R) : ∀ a : List R, scaleL K s (scaleL K t a) = scaleL K (K.mul s t) a
  | [] => rfl
  | x :: a => by
    show K.mul s (K.mul t x) :: scaleL K s (scaleL K t a) = K.mul (K.mul s t) x :: scaleL K (K.mul s t) a
    rw [scale_scaleL s t a, K.mul_assoc]

theorem inv_ne (h10 : K.one ≠ K.zero) (x : R) (hx : x ≠ K.zero) : F.inv x ≠ K.zero := by
  intro e
  have := F.mul_inv x hx
  rw [e, DetChain.mul_zero] at this
  exact h10 this.symm

/-- **The Migdal step is a rescaled polynomial map.** -/
theorem mk_proj (h10 : K.one ≠ K.zero) (L : Nat) (a : List R) (hP : cgc K (K.one :: a) (K.one :: a) 0 ≠ K.zero)
    (hQ : cgc K (cgP K (K.one :: a) (K.one :: a) (L + 1)) (cgP K (K.one :: a) (K.one :: a) (L + 1)) 0 ≠ K.zero)
    (c : R) (hc : c ≠ K.zero) :
    ∃ κ, mk K O F L a = scaleL K κ (Wm K O F L (scaleL K c (K.one :: a))) := by
  let v := K.one :: a
  let P := cgP K v v (L + 1)
  let Q := cgP K P P (L + 1)
  have e1 : mk K O F L a = decM K O F 0 (nprod K O F (nprod K O F v v (L + 1)) (nprod K O F v v (L + 1)) (L + 1)) := rfl
  rw [e1, nprod_eq K O F v v, nprod_scale K O F _ _ (inv_ne K O F h10 _ hP) (inv_ne K O F h10 _ hP) P P hQ, nprod_eq K O F P P,
    decM_scale, Wm_scale]
  refine ⟨K.mul (pwR K (F.inv (cgc K P P 0)) 4) (F.inv (pwR K c 16)), ?_⟩
  rw [scale_scaleL]
  have hc16 : pwR K c 16 ≠ K.zero := by
    intro e
    have : ∀ m, pwR K c m ≠ K.zero := by
      intro m; induction m with
      | zero => exact h10
      | succ m ih => exact mul_ne K O F _ _ ih hc
    exact this 16 e
  have k : K.mul (K.mul (pwR K (F.inv (cgc K P P 0)) 4) (F.inv (pwR K c 16))) (pwR K c 16) = pwR K (F.inv (cgc K P P 0)) 4 := by
    rw [K.mul_assoc, K.mul_comm (F.inv _), F.mul_inv _ hc16, K.mul_comm, K.one_mul]
  rw [k]; rfl

/-- mk L a with its normalising constant: mk L a = (Q₀⁻¹)⁴ · Wm(1 :: a) -/
theorem mk_eq (h10 : K.one ≠ K.zero) (L : Nat) (a : List R) (hP : cgc K (K.one :: a) (K.one :: a) 0 ≠ K.zero)
    (hQ : cgc K (cgP K (K.one :: a) (K.one :: a) (L + 1)) (cgP K (K.one :: a) (K.one :: a) (L + 1)) 0 ≠ K.zero) :
    mk K O F L a = scaleL K (pwR K (F.inv (cgc K (cgP K (K.one :: a) (K.one :: a) (L + 1)) (cgP K (K.one :: a) (K.one :: a) (L + 1)) 0)) 4)
      (Wm K O F L (K.one :: a)) := by
  let v := K.one :: a
  let P := cgP K v v (L + 1)
  have e1 : mk K O F L a = decM K O F 0 (nprod K O F (nprod K O F v v (L + 1)) (nprod K O F v v (L + 1)) (L + 1)) := rfl
  rw [e1, nprod_eq K O F v v, nprod_scale K O F _ _ (inv_ne K O F h10 _ hP) (inv_ne K O F h10 _ hP) P P hQ, nprod_eq K O F P P,
    decM_scale]
  rfl

theorem inv_one' (h10 : K.one ≠ K.zero) : F.inv K.one = K.one := by
  have := F.mul_inv K.one h10; rw [K.one_mul] at this; exact this

/-- **The Migdal step keeps the head exactly 1.** -/
theorem mk_head1 (h10 : K.one ≠ K.zero) (L : Nat) (a : List R) (hP : cgc K (K.one :: a) (K.one :: a) 0 ≠ K.zero)
    (hQ : cgc K (cgP K (K.one :: a) (K.one :: a) (L + 1)) (cgP K (K.one :: a) (K.one :: a) (L + 1)) 0 ≠ K.zero) :
    mk K O F L a = K.one :: (mk K O F L a).tail := by
  rw [mk_eq K O F h10 L a hP hQ]
  generalize hq : cgc K (cgP K (K.one :: a) (K.one :: a) (L + 1)) (cgP K (K.one :: a) (K.one :: a) (L + 1)) 0 = q at hQ
  show scaleL K _ (decM K O F 0 (lmap (fun n => cgc K (cgP K (K.one :: a) (K.one :: a) (L + 1)) (cgP K (K.one :: a) (K.one :: a) (L + 1)) n) 0 (L + 1))) = _
  show scaleL K _ (decM K O F 0 (cgc K (cgP K (K.one :: a) (K.one :: a) (L + 1)) (cgP K (K.one :: a) (K.one :: a) (L + 1)) 0 :: _)) = _
  rw [hq]
  show K.mul (pwR K (F.inv q) 4) (K.mul (pwR K q 4) (pwR K (F.inv (cN K (0 + 1))) 3)) :: _ = K.one :: _
  have c1 : cN K (0 + 1) = K.one := SU2CharExp.cN_one K
  rw [c1, inv_one' K O F h10, SU2Strong4D.pw_one, ← K.mul_assoc, ← GKS2.pwR_mul, K.mul_comm (F.inv q), F.mul_inv q hQ,
    SU2Strong4D.pw_one, K.one_mul]
  rfl

/-- the polynomial form of the cone condition, relative to the head w₀ -/
def BdW (r w0 : R) : Nat → List R → Prop
  | _, [] => True
  | m, c :: W => (O.le K.zero c ∧ O.le c (K.mul (K.mul (cN K (m + 1)) (pwR K r (4 * m))) w0)) ∧ BdW r w0 (m + 1) W

/-- **Cone membership from polynomial inequalities:** κ ≥ 0, κ w₀ = 1 and BdW ⇒ Bd for κ·W. -/
theorem bd_scale (r κ w0 : R) (hκ : O.le K.zero κ) (hk : K.mul κ w0 = K.one) :
    ∀ (m : Nat) (W : List R), BdW K O r w0 m W → ConeBound.Bd K O r m (scaleL K κ W)
  | _, [], _ => trivial
  | m, c :: W, h => by
    refine ⟨⟨O.mul_nonneg _ _ hκ h.1.1, ?_⟩, bd_scale r κ w0 hκ hk (m + 1) W h.2⟩
    have := O.mul_le_mul_right _ _ _ h.1.2 hκ
    have e : K.mul (K.mul (K.mul (cN K (m + 1)) (pwR K r (4 * m))) w0) κ = K.mul (cN K (m + 1)) (pwR K r (4 * m)) := by
      rw [K.mul_assoc, K.mul_comm w0, hk, K.mul_comm, K.one_mul]
    rw [e, K.mul_comm c] at this; exact this

end ProjMK

#print axioms ProjMK.mk_proj
#print axioms ProjMK.bd_scale
#print axioms ProjMK.mk_head1
