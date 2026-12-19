/-
  lang/SCBInv — SC_MAP step S11-B5a (from Λ algebraic to B(X)): the assembly of the inverse of L^s on H^i.
  On the correspondences of lang/SCBDef, add the hypothesis that algebraic Künneth matrices are closed under
  scalar multiples (AlgScal; the coefficient ring of algebraic correspondences, ℚ in B(X)). Then operators acting
  like algebraic correspondences are closed under scalars, finite sums and powers (algOp_scal, algOp_zero,
  algOp_sum, algOp_pow), and they only read the coordinates below n (algOp_resp). Suppose that on H^i, with
  s = d − i,
      v = Σ_(t<T) π_t v,   π_t L^s = L^s π_t,   Λ^s L^s π_t v = c_t π_t v,   u_t c_t = 1,
  with every π_t algebraic (the string projectors: Lagrange polynomials in Λ L, lang/SCBC, lang/SCLamEig; the
  constants c_t of lang/SCLamPow). Then f = Σ_t u_t Λ^s π_t satisfies f (L^s v) = v on H^i (inv_on), and f is
  algebraic as soon as Λ is, so B(X) holds (lefB_of_proj).
    scM, AlgScal, mc_swap, act_scM, algOp_scal, algOp_zero, sumOp, algOp_sum, lamPow, algOp_pow, algOp_resp,
    inv_loop, inv_on, lefB_of_proj
  Lean 4 core plus lang/SCBDef; proofs by hand, no axioms.
-/
import lang.SCBDef

namespace SCBInv

open LibSemi LibSum SCKun SCBDef

section
variable {R : Type} (K : CSemi R)

/-- c · A. -/
def scM (c : R) (A : Nat → Nat → R) : Nat → Nat → R := fun i k => K.mul c (A i k)

/-- algebraic Künneth matrices are closed under scalar multiples. -/
def AlgScal (C : CorrData R) : Prop := ∀ c A, C.Alg A → C.Alg (scM K c A)

theorem mc_swap (a b c : R) : K.mul a (K.mul b c) = K.mul b (K.mul a c) := by
  rw [← K.mul_assoc, K.mul_comm a b, K.mul_assoc]

theorem act_scM (n : Nat) (P : Nat → Nat → R) (c : R) (A : Nat → Nat → R) (v : Nat → R) (k : Nat) :
    act K n P (scM K c A) v k = K.mul c (act K n P A v k) := by
  show sum K (fun l => K.mul (vm K n v P l) (K.mul c (A l k))) (rng n)
    = K.mul c (sum K (fun l => K.mul (vm K n v P l) (A l k)) (rng n))
  rw [mul_sum]
  exact sum_ext K _ _ (fun l => mc_swap K (vm K n v P l) c (A l k)) (rng n)

theorem algOp_scal (C : CorrData R) (hS : AlgScal K C) (c : R) (f : (Nat → R) → Nat → R) (hf : AlgOp K C f) :
    AlgOp K C (fun v k => K.mul c (f v k)) := by
  obtain ⟨A, hA, eA⟩ := hf
  exact ⟨scM K c A, hS c A hA, fun v k hk => by rw [act_scM, eA v k hk]⟩

theorem algOp_zero (C : CorrData R) (hS : AlgScal K C) (hD : DiagAx K C) : AlgOp K C (fun _ _ => K.zero) := by
  obtain ⟨A, hA, _⟩ := hD
  exact ⟨scM K K.zero A, hS K.zero A hA, fun v k _ => by
    rw [act_scM]
    exact K.zero_mul _⟩

/-- Σ_(t<T) f_t. -/
def sumOp (f : Nat → (Nat → R) → Nat → R) : Nat → (Nat → R) → Nat → R
  | 0 => fun _ _ => K.zero
  | T + 1 => fun v k => K.add (sumOp f T v k) (f T v k)

theorem algOp_sum (C : CorrData R) (hC : AlgClosed K C) (hS : AlgScal K C) (hD : DiagAx K C)
    (f : Nat → (Nat → R) → Nat → R) : ∀ T, (∀ t, t < T → AlgOp K C (f t)) → AlgOp K C (sumOp K f T)
  | 0, _ => algOp_zero K C hS hD
  | T + 1, h => algOp_add K C hC (sumOp K f T) (f T)
      (algOp_sum C hC hS hD f T (fun t ht => h t (Nat.lt_succ_of_lt ht))) (h T (Nat.lt_succ_self T))

/-- Λ^s. -/
def lamPow (G : (Nat → R) → Nat → R) : Nat → (Nat → R) → Nat → R
  | 0 => fun v => v
  | s + 1 => fun v => G (lamPow G s v)

theorem algOp_pow (C : CorrData R) (hC : AlgClosed K C) (hD : DiagAx K C) (G : (Nat → R) → Nat → R)
    (hG : AlgOp K C G) : ∀ s, AlgOp K C (lamPow G s)
  | 0 => algOp_id K C hD
  | s + 1 => algOp_comp K C hC (lamPow G s) G (algOp_pow C hC hD G hG s) hG

/-- an algebraic operator only reads the coordinates below n. -/
theorem algOp_resp (C : CorrData R) (f : (Nat → R) → Nat → R) (hf : AlgOp K C f) (w w' : Nat → R)
    (h : ∀ j, j < C.n → w j = w' j) (k : Nat) (hk : k < C.n) : f w k = f w' k := by
  obtain ⟨A, _, eA⟩ := hf
  exact (eA w k hk).symm.trans ((act_ext_lt K C.n C.P A w w' h k).trans (eA w' k hk))

theorem inv_loop (C : CorrData R) (G Ls : (Nat → R) → Nat → R) (hG : AlgOp K C G)
    (π : Nat → (Nat → R) → Nat → R) (c u : Nat → R) (v : Nat → R) (k : Nat) (hk : k < C.n) : ∀ T,
    (∀ t, t < T → ∀ j, j < C.n → π t (Ls v) j = Ls (π t v) j) →
    (∀ t, t < T → G (Ls (π t v)) k = K.mul (c t) (π t v k)) →
    (∀ t, t < T → K.mul (u t) (c t) = K.one) →
    sumOp K (fun t w k => K.mul (u t) (G (π t w) k)) T (Ls v) k = sumOp K π T v k
  | 0, _, _, _ => rfl
  | T + 1, hcomm, heig, hunit => by
    show K.add (sumOp K (fun t w k => K.mul (u t) (G (π t w) k)) T (Ls v) k) (K.mul (u T) (G (π T (Ls v)) k))
      = K.add (sumOp K π T v k) (π T v k)
    rw [inv_loop C G Ls hG π c u v k hk T (fun t ht => hcomm t (Nat.lt_succ_of_lt ht))
      (fun t ht => heig t (Nat.lt_succ_of_lt ht)) (fun t ht => hunit t (Nat.lt_succ_of_lt ht)),
      algOp_resp K C G hG (π T (Ls v)) (Ls (π T v)) (hcomm T (Nat.lt_succ_self T)) k hk,
      heig T (Nat.lt_succ_self T), ← K.mul_assoc, hunit T (Nat.lt_succ_self T), K.one_mul]

/-- **Σ_t u_t Λ^s π_t inverts L^s on the classes that split along the strings.** -/
theorem inv_on (C : CorrData R) (G Ls : (Nat → R) → Nat → R) (hG : AlgOp K C G) (T : Nat)
    (π : Nat → (Nat → R) → Nat → R) (c u : Nat → R) (v : Nat → R)
    (hsplit : ∀ k, k < C.n → v k = sumOp K π T v k)
    (hcomm : ∀ t, t < T → ∀ j, j < C.n → π t (Ls v) j = Ls (π t v) j)
    (heig : ∀ t, t < T → ∀ k, k < C.n → G (Ls (π t v)) k = K.mul (c t) (π t v k))
    (hunit : ∀ t, t < T → K.mul (u t) (c t) = K.one) (k : Nat) (hk : k < C.n) :
    sumOp K (fun t w k => K.mul (u t) (G (π t w) k)) T (Ls v) k = v k :=
  (inv_loop K C G Ls hG π c u v k hk T hcomm (fun t ht => heig t ht k hk) hunit).trans (hsplit k hk).symm

/-- **B(X) from an algebraic Λ and algebraic string projectors**: in every degree i ≤ d, if H^i splits along
  algebraic projectors π_t commuting with L^(d−i), on whose images Λ^(d−i) L^(d−i) is multiplication by an
  invertible c_t, then some algebraic correspondence inverts L^(d−i) on H^i. -/
theorem lefB_of_proj (C : CorrData R) (hC : AlgClosed K C) (hS : AlgScal K C) (hD : DiagAx K C)
    (G : (Nat → R) → Nat → R) (hG : AlgOp K C G)
    (hproj : ∀ i, i ≤ C.d → Exists fun T : Nat => Exists fun π : Nat → (Nat → R) → Nat → R =>
      Exists fun c : Nat → R => Exists fun u : Nat → R =>
        (∀ t, t < T → AlgOp K C (π t)) ∧ (∀ t, t < T → K.mul (u t) (c t) = K.one) ∧
        ∀ v, C.Deg i v →
          (∀ k, k < C.n → v k = sumOp K π T v k) ∧
          (∀ t, t < T → ∀ j, j < C.n → π t (Lpow C (C.d - i) v) j = Lpow C (C.d - i) (π t v) j) ∧
          (∀ t, t < T → ∀ k, k < C.n →
            lamPow G (C.d - i) (Lpow C (C.d - i) (π t v)) k = K.mul (c t) (π t v k))) :
    LefB K C := fun i hi => by
  obtain ⟨T, π, c, u, hπ, hunit, hv⟩ := hproj i hi
  have hf : AlgOp K C (sumOp K (fun t w k => K.mul (u t) (lamPow G (C.d - i) (π t w) k)) T) :=
    algOp_sum K C hC hS hD _ T (fun t ht =>
      algOp_scal K C hS (u t) (fun w => lamPow G (C.d - i) (π t w))
        (algOp_comp K C hC (π t) (lamPow G (C.d - i)) (hπ t ht) (algOp_pow K C hC hD G hG (C.d - i))))
  obtain ⟨κ, hκ, e⟩ := hf
  exact ⟨κ, hκ, fun v hdv k hk => by
    obtain ⟨hsplit, hcomm, heig⟩ := hv v hdv
    exact (e _ k hk).trans (inv_on K C (lamPow G (C.d - i)) (Lpow C (C.d - i))
      (algOp_pow K C hC hD G hG (C.d - i)) T π c u v hsplit hcomm heig hunit k hk)⟩

end

end SCBInv

#print axioms SCBInv.scM
#print axioms SCBInv.AlgScal
#print axioms SCBInv.mc_swap
#print axioms SCBInv.act_scM
#print axioms SCBInv.algOp_scal
#print axioms SCBInv.algOp_zero
#print axioms SCBInv.sumOp
#print axioms SCBInv.algOp_sum
#print axioms SCBInv.lamPow
#print axioms SCBInv.algOp_pow
#print axioms SCBInv.algOp_resp
#print axioms SCBInv.inv_loop
#print axioms SCBInv.inv_on
#print axioms SCBInv.lefB_of_proj
