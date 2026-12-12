/-
  stmt/clay/GaugeGrpLem — T45C toolkit: evaluation of the polynomials of stmt/clay/GaugeGrp at a rational point is a
  ring homomorphism (sums, products, scaling, substitution), and a polynomial in the ideal of a list of equations
  vanishes wherever the equations vanish.  Lean 4 core only, no axioms.
-/
import stmt.clay.GaugeGrp

namespace Open.YangMillsC.Lem

open LibRat Open.YangMills Open.YangMillsC LibRing

theorem evMono_append (ρ : Nat → Q) (m n : List Nat) :
    evMono ρ (m ++ n) = mulQ (evMono ρ m) (evMono ρ n) := by
  induction m with
  | nil => show evMono ρ n = ratR.mul ratR.one (evMono ρ n); lib_ring
  | cons v m ih =>
    show ratR.mul (ρ v) (evMono ρ (m ++ n)) = ratR.mul (ratR.mul (ρ v) (evMono ρ m)) (evMono ρ n)
    rw [ih]; show ratR.mul (ρ v) (ratR.mul (evMono ρ m) (evMono ρ n)) = _; lib_ring

theorem evP_add (ρ : Nat → Q) (p q : MP) : evP ρ (mpAdd p q) = addQ (evP ρ p) (evP ρ q) := by
  induction p with
  | nil => show evP ρ q = ratR.add ratR.zero (evP ρ q); lib_ring
  | cons t r ih =>
    cases t with
    | mk c m =>
      show ratR.add (ratR.mul c (evMono ρ m)) (evP ρ (mpAdd r q)) =
        ratR.add (ratR.add (ratR.mul c (evMono ρ m)) (evP ρ r)) (evP ρ q)
      rw [ih]; show ratR.add (ratR.mul c (evMono ρ m)) (ratR.add (evP ρ r) (evP ρ q)) = _; lib_ring

theorem evP_scale (ρ : Nat → Q) (c : Q) (m : List Nat) (p : MP) :
    evP ρ (mpScale c m p) = mulQ (mulQ c (evMono ρ m)) (evP ρ p) := by
  induction p with
  | nil => show ratR.zero = ratR.mul (ratR.mul c (evMono ρ m)) ratR.zero; lib_ring
  | cons t r ih =>
    cases t with
    | mk d n =>
      show ratR.add (ratR.mul (ratR.mul c d) (evMono ρ (m ++ n))) (evP ρ (mpScale c m r)) =
        ratR.mul (ratR.mul c (evMono ρ m)) (ratR.add (ratR.mul d (evMono ρ n)) (evP ρ r))
      rw [ih, evMono_append]
      show ratR.add (ratR.mul (ratR.mul c d) (ratR.mul (evMono ρ m) (evMono ρ n)))
        (ratR.mul (ratR.mul c (evMono ρ m)) (evP ρ r)) = _
      lib_ring

theorem evP_mul (ρ : Nat → Q) (p q : MP) : evP ρ (mpMul p q) = mulQ (evP ρ p) (evP ρ q) := by
  induction p with
  | nil => show ratR.zero = ratR.mul ratR.zero (evP ρ q); lib_ring
  | cons t r ih =>
    cases t with
    | mk c m =>
      show evP ρ (mpAdd (mpScale c m q) (mpMul r q)) =
        ratR.mul (ratR.add (ratR.mul c (evMono ρ m)) (evP ρ r)) (evP ρ q)
      rw [evP_add, evP_scale, ih]
      show ratR.add (ratR.mul (ratR.mul c (evMono ρ m)) (evP ρ q)) (ratR.mul (evP ρ r) (evP ρ q)) = _
      lib_ring

theorem evP_neg (ρ : Nat → Q) (p : MP) : evP ρ (mpNeg p) = negQ (evP ρ p) := by
  show evP ρ (mpScale (negQ oneQ) [] p) = _
  rw [evP_scale]; show ratR.mul (ratR.mul (ratR.neg ratR.one) ratR.one) (evP ρ p) = ratR.neg (evP ρ p); lib_ring

theorem evP_sub (ρ : Nat → Q) (p q : MP) : evP ρ (mpSub p q) = qsub (evP ρ p) (evP ρ q) := by
  show evP ρ (mpAdd p (mpNeg q)) = _
  rw [evP_add, evP_neg]; rfl

theorem evP_C (ρ : Nat → Q) (c : Q) : evP ρ (mpC c) = c := by
  show ratR.add (ratR.mul c ratR.one) ratR.zero = c; lib_ring

theorem evP_V (ρ : Nat → Q) (v : Nat) : evP ρ (mpV v) = ρ v := by
  show ratR.add (ratR.mul ratR.one (ratR.mul (ρ v) ratR.one)) ratR.zero = ρ v; lib_ring

theorem evP_substMono (ρ : Nat → Q) (s : Nat → MP) (m : List Nat) :
    evP ρ (substMono s m) = evMono (fun v => evP ρ (s v)) m := by
  induction m with
  | nil => exact evP_C ρ oneQ
  | cons v m ih => show evP ρ (mpMul (s v) (substMono s m)) = _; rw [evP_mul, ih]; rfl

/-- evaluation commutes with substitution -/
theorem evP_subst (ρ : Nat → Q) (s : Nat → MP) (p : MP) :
    evP ρ (subst s p) = evP (fun v => evP ρ (s v)) p := by
  induction p with
  | nil => rfl
  | cons t r ih =>
    cases t with
    | mk c m =>
      show evP ρ (mpAdd (mpScale c [] (substMono s m)) (subst s r)) = _
      rw [evP_add, evP_scale, evP_substMono, ih]
      show ratR.add (ratR.mul (ratR.mul c ratR.one) (evMono (fun v => evP ρ (s v)) m))
        (evP (fun v => evP ρ (s v)) r) =
        ratR.add (ratR.mul c (evMono (fun v => evP ρ (s v)) m)) (evP (fun v => evP ρ (s v)) r)
      lib_ring

/-- a member of the ideal of gens vanishes where every generator vanishes -/
theorem InId_ev (gens : List MP) (ρ : Nat → Q) (hg : ∀ g, g ∈ gens → evP ρ g = zeroQ) :
    ∀ p, InId gens p → evP ρ p = zeroQ := by
  intro p h
  induction h with
  | zero => rfl
  | gen g q hm =>
    rw [evP_mul, hg g hm]; show ratR.mul (evP ρ q) ratR.zero = ratR.zero; lib_ring
  | add p q _ _ ih1 ih2 =>
    rw [evP_add, ih1, ih2]; show ratR.add ratR.zero ratR.zero = ratR.zero; lib_ring
  | congr p q he _ ih => rw [← he ρ]; exact ih

/-- the combination sum q_i g_i of a certificate list of (multiplier, generator) pairs -/
def combo : List (MP × MP) → MP
  | [] => []
  | (q, g) :: r => mpAdd (mpMul q g) (combo r)

theorem InId_combo (gens : List MP) : ∀ cs : List (MP × MP), (∀ c, c ∈ cs → c.2 ∈ gens) → InId gens (combo cs)
  | [], _ => InId.zero
  | (q, g) :: r, h =>
    InId.add _ _ (InId.gen g q (h (q, g) (List.Mem.head _)))
      (InId_combo gens r (fun c hc => h c (List.Mem.tail _ hc)))

/-- ideal membership from an explicit certificate: p is the polynomial sum q_1 g_1 + ... with every g_i a generator -/
theorem InId_cert (gens : List MP) (cs : List (MP × MP)) (p : MP) (h : ∀ c, c ∈ cs → c.2 ∈ gens)
    (he : PEq (combo cs) p) : InId gens p :=
  InId.congr _ _ he (InId_combo gens cs h)

end Open.YangMillsC.Lem

#print axioms Open.YangMillsC.Lem.evMono_append
#print axioms Open.YangMillsC.Lem.evP_add
#print axioms Open.YangMillsC.Lem.evP_scale
#print axioms Open.YangMillsC.Lem.evP_mul
#print axioms Open.YangMillsC.Lem.evP_neg
#print axioms Open.YangMillsC.Lem.evP_sub
#print axioms Open.YangMillsC.Lem.evP_C
#print axioms Open.YangMillsC.Lem.evP_V
#print axioms Open.YangMillsC.Lem.evP_substMono
#print axioms Open.YangMillsC.Lem.evP_subst
#print axioms Open.YangMillsC.Lem.InId_ev
#print axioms Open.YangMillsC.Lem.InId_combo
#print axioms Open.YangMillsC.Lem.InId_cert
