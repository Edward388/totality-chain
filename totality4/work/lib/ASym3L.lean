/-
  lib/ASym3L.lean — T46 shared library (G2555, for agent1 (Sym³ of CM forms: L(Sym³ f) = L(ψ³) L(ψ, s − 1), local, split p)):
  convolution cv over intR (LibNewton.cv, LibCvAlg):
    poly2 t p         the Euler polynomial (1, −t, p, 0, …)
    cv_zeroL, cv_head finitely supported left factors
    inv_V             poly2 t p ∗ V(t, p) = δ₀                   (1 − tX + pX²)·Σ V_m X^m = 1
    v_scale           c^m V_m(t, p) = V_m(c t, c² p)
    inv_prod          (f ∗ g) ∗ (A ∗ B) = δ₀ when f ∗ A = δ₀ and g ∗ B = δ₀
    sym3_local        split p:  (poly2 W₃ p³ ∗ poly2 (pW₁) p³) ∗ (aJ₃(p^·) ∗ p^· aZ(p^·)) = δ₀
    poly4_coeffs      poly2 a b ∗ poly2 c d = (1, −(a+c), b + d + ac, −(ad + bc), bd, 0, …)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CvAlg
import lib.IntRing
import lib.TraceDet
import lib.AJRec
import lib.AVPoly

namespace LibASym3L
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict

def poly2 (t p : Int) : Nat → Int
  | 0 => 1
  | 1 => -t
  | 2 => p
  | _ + 3 => 0

theorem cv_zeroL : ∀ (k : Nat) (h g : Nat → Int), (∀ i, h i = 0) → cv intR h g k = 0
  | 0, h, g, hz => by show h 0 * g 0 = 0; rw [hz 0]; lib_int
  | k + 1, h, g, hz => by
    show h 0 * g (k + 1) + cv intR (fun i => h (i + 1)) g k = 0
    rw [hz 0, cv_zeroL k (fun i => h (i + 1)) g (fun i => hz (i + 1))]; lib_int

theorem cv_head : ∀ (k : Nat) (h g : Nat → Int), (∀ i, h (i + 1) = 0) → cv intR h g k = h 0 * g k
  | 0, _, _, _ => rfl
  | k + 1, h, g, hz => by
    show h 0 * g (k + 1) + cv intR (fun i => h (i + 1)) g k = _
    rw [cv_zeroL k (fun i => h (i + 1)) g hz]; lib_int

/-- **The Euler polynomial inverts the V series.** -/
theorem inv_V (t p : Int) : ∀ k, cv intR (poly2 t p) (V t p) k = dl intR 1 k
  | 0 => rfl
  | 1 => by show 1 * t + (-t * 1) = 0; lib_int
  | k + 2 => by
    show 1 * V t p (k + 2) + (-t * V t p (k + 1) + cv intR (fun i => poly2 t p (i + 2)) (V t p) k) = 0
    rw [cv_head k (fun i => poly2 t p (i + 2)) (V t p) (fun _ => rfl)]
    show 1 * (t * V t p (k + 1) - p * V t p k) + (-t * V t p (k + 1) + p * V t p k) = 0
    generalize V t p (k + 1) = A
    generalize V t p k = B
    lib_int

theorem v_scale (c t p : Int) : ∀ m, powZ c m * V t p m = V (c * t) (c * c * p) m ∧
    powZ c (m + 1) * V t p (m + 1) = V (c * t) (c * c * p) (m + 1)
  | 0 => ⟨by show (1 : Int) * 1 = 1; lib_int, by show c * 1 * t = c * t; lib_int⟩
  | m + 1 => by
    obtain ⟨h0, h1⟩ := v_scale c t p m
    refine ⟨h1, ?_⟩
    show c * (c * powZ c m) * (t * V t p (m + 1) - p * V t p m) =
      c * t * V (c * t) (c * c * p) (m + 1) - c * c * p * V (c * t) (c * c * p) m
    rw [← h0, ← h1]
    show _ = c * t * (c * powZ c m * V t p (m + 1)) - c * c * p * (powZ c m * V t p m)
    generalize powZ c m = P
    generalize V t p (m + 1) = A
    generalize V t p m = B
    lib_int

theorem dl_dl : ∀ k, cv intR (dl intR (1 : Int)) (dl intR 1) k = dl intR 1 k := fun k => by
  rw [cv_dl_r]
  show dl intR 1 k * 1 = _
  generalize dl intR (1 : Int) k = a
  lib_int

/-- **Inverse of a product series.** -/
theorem inv_prod (f g A B : Nat → Int) (hA : ∀ k, cv intR f A k = dl intR 1 k) (hB : ∀ k, cv intR g B k = dl intR 1 k) :
    ∀ k, cv intR (fun i => cv intR f g i) (fun i => cv intR A B i) k = dl intR 1 k := fun k => by
  -- (f g)(A B) = f (g (A B)) = f ((A B) g) = f (A (B g)) = (f A)(B g) = (f A)(g B)
  rw [cv_assoc intR k f g (fun i => cv intR A B i)]
  rw [cv_ext intR k f f _ (fun i => cv intR A (fun j => cv intR B g j) i) (fun _ => rfl) (fun i => by
    rw [cv_comm intR i g, cv_assoc])]
  rw [← cv_assoc intR k f A (fun j => cv intR B g j)]
  rw [cv_ext intR k _ (dl intR 1) _ (dl intR 1) (fun i => hA i) (fun i => by rw [cv_comm intR i B g]; exact hB i)]
  exact dl_dl k

theorem poly4_coeffs (a b c d : Int) :
    cv intR (poly2 a b) (poly2 c d) 0 = 1 ∧ cv intR (poly2 a b) (poly2 c d) 1 = -(a + c) ∧
    cv intR (poly2 a b) (poly2 c d) 2 = b + d + a * c ∧ cv intR (poly2 a b) (poly2 c d) 3 = -(a * d + b * c) ∧
    cv intR (poly2 a b) (poly2 c d) 4 = b * d ∧ ∀ k, cv intR (poly2 a b) (poly2 c d) (k + 5) = 0 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show 1 * -c + (-a * 1) = -(a + c); lib_int
  · show 1 * d + (-a * -c + b * 1) = b + d + a * c; lib_int
  · show 1 * 0 + (-a * d + (b * -c + 0 * 1)) = -(a * d + b * c); lib_int
  · show 1 * 0 + (-a * 0 + (b * d + (0 * -c + 0 * 1))) = b * d; lib_int
  · intro k
    show 1 * 0 + (-a * 0 + (b * 0 + cv intR (fun i => poly2 a b (i + 3)) (poly2 c d) (k + 2))) = 0
    rw [cv_zeroL (k + 2) (fun i => poly2 a b (i + 3)) (poly2 c d) (fun _ => rfl)]
    lib_int

/-- **Sym³ of a CM form at a split prime: L(Sym³ f) = L(ψ³) L(ψ, s − 1) (local, coefficientwise).**
  Here 2x + y = aZ(p) and W₃ = lucas (2x + y) p 3 = aJ₃(p). -/
theorem sym3_local (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (n : Nat) :
    cv intR (fun i => cv intR (poly2 (lucas (2 * x + y) (p : Int) 3) (powI (p : Int) 3))
        (poly2 ((p : Int) * aZ k e p) ((p : Int) * (p : Int) * (p : Int))) i)
      (fun i => cv intR (fun m => (aJ k e 3 (pN p m)).1) (fun m => powZ (p : Int) m * aZ k e (pN p m)) i) n
      = dl intR 1 n := by
  apply inv_prod
  · intro j
    rw [cv_ext intR j _ _ (fun m => (aJ k e 3 (pN p m)).1) (V (lucas (2 * x + y) (p : Int) 3) (powI (p : Int) 3))
      (fun _ => rfl) (fun m => by rw [aJ_pow k e 3 h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m])]
    exact inv_V _ _ j
  · intro j
    rw [cv_ext intR j _ _ (fun m => powZ (p : Int) m * aZ k e (pN p m)) (V ((p : Int) * aZ k e p) ((p : Int) * (p : Int) * (p : Int)))
      (fun _ => rfl) (fun m => by
        show powZ (p : Int) m * aZ k e (pN p m) = _
        rw [aZ_pow k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m]
        exact (v_scale (p : Int) (aZ k e p) (p : Int) m).1)]
    exact inv_V _ _ j

end LibASym3L

#print axioms LibASym3L.cv_head
#print axioms LibASym3L.inv_V
#print axioms LibASym3L.v_scale
#print axioms LibASym3L.inv_prod
#print axioms LibASym3L.poly4_coeffs
#print axioms LibASym3L.sym3_local

#print axioms LibASym3L.cv_zeroL
#print axioms LibASym3L.dl_dl
