/-
  stmt/clay/IdAlg — T45C-c5 toolkit: algebra of ideal membership (GaugeGrp.InId) and of the partial Haar integral partH.
    InId_mul      InId gens p → InId gens (r · p)
    InId_sub      InId gens p → InId gens q → InId gens (p − q)
    subst_diff    s v − s' v ∈ I for every variable v  ⇒  subst s p − subst s' p ∈ I   (telescoping over monomials)
    partH_app     partH (p ++ q) = partH p ++ partH q
    partH_mul     r without first-matrix variables  ⇒  partH (r · F) ≡ r · partH F
  Lean 4 core only, no axioms.
-/
import stmt.clay.GaugeGrpLem

namespace Open.YangMillsC.IdAlg

open LibRat Open.YangMills Open.YangMillsC LibRing Open.YangMillsC.Lem

theorem peq_refl (p : MP) : PEq p p := fun _ => rfl

theorem InId_mul (gens : List MP) (r : MP) : ∀ p, InId gens p → InId gens (mpMul r p) := by
  intro p h
  induction h with
  | zero =>
    refine InId.congr [] _ (fun ρ => ?_) InId.zero
    rw [evP_mul]
    all_goals (show ratR.zero = ratR.mul (evP ρ r) ratR.zero; lib_ring)
  | gen g q hg =>
    refine InId.congr _ _ (fun ρ => ?_) (InId.gen g (mpMul r q) hg)
    rw [evP_mul, evP_mul, evP_mul, evP_mul]
    all_goals (show ratR.mul (ratR.mul (evP ρ r) (evP ρ q)) (evP ρ g) = ratR.mul (evP ρ r) (ratR.mul (evP ρ q) (evP ρ g)); lib_ring)
  | add p q _ _ ih1 ih2 =>
    refine InId.congr _ _ (fun ρ => ?_) (InId.add _ _ ih1 ih2)
    rw [evP_add, evP_mul, evP_mul, evP_mul, evP_add]
    all_goals (show ratR.add (ratR.mul (evP ρ r) (evP ρ p)) (ratR.mul (evP ρ r) (evP ρ q)) = ratR.mul (evP ρ r) (ratR.add (evP ρ p) (evP ρ q)); lib_ring)
  | congr p q he _ ih => exact InId.congr _ _ (fun ρ => by rw [evP_mul, evP_mul, he ρ]) ih

theorem InId_scale (gens : List MP) (c : Q) (p : MP) (h : InId gens p) : InId gens (mpScale c [] p) :=
  InId.congr _ _ (fun ρ => by
    rw [evP_mul, evP_scale, evP_C]
    show ratR.mul c (evP ρ p) = ratR.mul (ratR.mul c ratR.one) (evP ρ p); lib_ring) (InId_mul gens (mpC c) p h)

theorem InId_sub (gens : List MP) (p q : MP) (hp : InId gens p) (hq : InId gens q) : InId gens (mpSub p q) :=
  InId.add _ _ hp (InId_scale gens _ q hq)

theorem InId_peq (gens : List MP) {p q : MP} (h : InId gens p) (e : PEq p q) : InId gens q := InId.congr _ _ e h

/-- the difference of two substitutions, monomial by monomial (only the variables of the monomial matter) -/
theorem mono_diff (gens : List MP) (s s' : Nat → MP) :
    ∀ m, (∀ v, v ∈ m → InId gens (mpSub (s v) (s' v))) → InId gens (mpSub (substMono s m) (substMono s' m))
  | [], _ => InId.congr [] _ (fun ρ => by
      rw [evP_sub, evP_substMono, evP_substMono]; show ratR.zero = ratR.add ratR.one (ratR.neg ratR.one); lib_ring) InId.zero
  | v :: m, hs => by
    have A := InId_mul gens (substMono s m) _ (hs v (List.Mem.head _))
    have B := InId_mul gens (s' v) _ (mono_diff gens s s' m (fun w hw => hs w (List.Mem.tail _ hw)))
    refine InId.congr _ _ (fun ρ => ?_) (InId.add _ _ A B)
    show evP ρ (mpAdd (mpMul (substMono s m) (mpSub (s v) (s' v))) (mpMul (s' v) (mpSub (substMono s m) (substMono s' m)))) =
      evP ρ (mpSub (mpMul (s v) (substMono s m)) (mpMul (s' v) (substMono s' m)))
    repeat (first | rw [evP_add] | rw [evP_mul] | rw [evP_sub])
    show ratR.add (ratR.mul (evP ρ (substMono s m)) (ratR.add (evP ρ (s v)) (ratR.neg (evP ρ (s' v)))))
        (ratR.mul (evP ρ (s' v)) (ratR.add (evP ρ (substMono s m)) (ratR.neg (evP ρ (substMono s' m))))) =
      ratR.add (ratR.mul (evP ρ (s v)) (evP ρ (substMono s m))) (ratR.neg (ratR.mul (evP ρ (s' v)) (evP ρ (substMono s' m))))
    lib_ring

/-- **substitutions that agree modulo the ideal on the variables of p give values of p that agree modulo the ideal** -/
theorem subst_diff (gens : List MP) (s s' : Nat → MP) :
    ∀ p, (∀ t, t ∈ p → ∀ v, v ∈ t.2 → InId gens (mpSub (s v) (s' v))) → InId gens (mpSub (subst s p) (subst s' p))
  | [], _ => InId.congr [] _ (fun ρ => by
      rw [evP_sub]; show ratR.zero = ratR.add ratR.zero (ratR.neg ratR.zero); lib_ring) InId.zero
  | (c, m) :: r, hs => by
    have A := InId_scale gens c _ (mono_diff gens s s' m (hs (c, m) (List.Mem.head _)))
    have B := subst_diff gens s s' r (fun t ht => hs t (List.Mem.tail _ ht))
    refine InId.congr _ _ (fun ρ => ?_) (InId.add _ _ A B)
    show evP ρ (mpAdd (mpScale c [] (mpSub (substMono s m) (substMono s' m))) (mpSub (subst s r) (subst s' r))) =
      evP ρ (mpSub (mpAdd (mpScale c [] (substMono s m)) (subst s r)) (mpAdd (mpScale c [] (substMono s' m)) (subst s' r)))
    repeat (first | rw [evP_add] | rw [evP_scale] | rw [evP_sub])
    show ratR.add (ratR.mul (ratR.mul c ratR.one) (ratR.add (evP ρ (substMono s m)) (ratR.neg (evP ρ (substMono s' m)))))
        (ratR.add (evP ρ (subst s r)) (ratR.neg (evP ρ (subst s' r)))) =
      ratR.add (ratR.add (ratR.mul (ratR.mul c ratR.one) (evP ρ (substMono s m))) (evP ρ (subst s r)))
        (ratR.neg (ratR.add (ratR.mul (ratR.mul c ratR.one) (evP ρ (substMono s' m))) (evP ρ (subst s' r))))
    lib_ring

/-! ## the partial integral -/

theorem app_assoc {α : Type} : ∀ (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc a b c)

theorem partH_app (N : Nat) (h : MP → Q) : ∀ (p q : MP), partH N h (mpAdd p q) = mpAdd (partH N h p) (partH N h q)
  | [], _ => rfl
  | (c, m) :: r, q => by
    show mpAdd (partMono N h c m) (partH N h (mpAdd r q)) = mpAdd (mpAdd (partMono N h c m) (partH N h r)) (partH N h q)
    rw [partH_app N h r q]
    exact (app_assoc _ _ _).symm

theorem scale_app (c : Q) (m : List Nat) : ∀ (p q : MP), mpScale c m (mpAdd p q) = mpAdd (mpScale c m p) (mpScale c m q)
  | [], _ => rfl
  | (d, n) :: r, q => by
    show (mulQ c d, m ++ n) :: mpScale c m (mpAdd r q) = (mulQ c d, m ++ n) :: mpAdd (mpScale c m r) (mpScale c m q)
    rw [scale_app c m r q]

theorem filter_app (f : Nat → Bool) : ∀ (m n : List Nat), (m ++ n).filter f = m.filter f ++ n.filter f
  | [], _ => rfl
  | a :: m, n => by
    show List.filter f (a :: (m ++ n)) = List.filter f (a :: m) ++ List.filter f n
    cases hfa : f a with
    | true =>
      simp only [List.filter, hfa]
      show a :: List.filter f (m ++ n) = a :: (List.filter f m ++ List.filter f n)
      rw [filter_app f m n]
    | false =>
      simp only [List.filter, hfa]
      exact filter_app f m n

theorem filter_none (f : Nat → Bool) : ∀ m : List Nat, (∀ v, v ∈ m → f v = false) → m.filter f = []
  | [], _ => rfl
  | a :: m, h => by
    have hfa : f a = false := h a (List.Mem.head _)
    simp only [List.filter, hfa]
    exact filter_none f m (fun v hv => h v (List.Mem.tail _ hv))

theorem filter_all (f : Nat → Bool) : ∀ m : List Nat, (∀ v, v ∈ m → f v = true) → m.filter f = m
  | [], _ => rfl
  | a :: m, h => by
    have hfa : f a = true := h a (List.Mem.head _)
    simp only [List.filter, hfa]
    exact congrArg (List.cons a) (filter_all f m (fun v hv => h v (List.Mem.tail _ hv)))

/-- a monomial with no variable of the first matrix -/
def NoX (N : Nat) (m : List Nat) : Prop := ∀ v, v ∈ m → isX N v = false

theorem partH_scale (N : Nat) (h : MP → Q) (c : Q) (m : List Nat) (hm : NoX N m) :
    ∀ F, PEq (partH N h (mpScale c m F)) (mpScale c m (partH N h F))
  | [] => fun _ => rfl
  | (d, n) :: r => fun ρ => by
    show evP ρ (mpAdd (partMono N h (mulQ c d) (m ++ n)) (partH N h (mpScale c m r))) =
      evP ρ (mpScale c m (mpAdd (partMono N h d n) (partH N h r)))
    have f1 : (m ++ n).filter (isX N) = n.filter (isX N) := by
      rw [filter_app, filter_none _ m hm] <;> rfl
    have f2 : (m ++ n).filter (fun v => !isX N v) = m ++ n.filter (fun v => !isX N v) := by
      rw [filter_app, filter_all _ m (fun v hv => by show (!isX N v) = true; rw [hm v hv]; rfl)]
    have e1 : evP ρ (partMono N h (mulQ c d) (m ++ n)) = evP ρ (mpScale c m (partMono N h d n)) := by
      show evP ρ [(mulQ (mulQ c d) (h [(oneQ, (m ++ n).filter (isX N))]), (m ++ n).filter (fun v => !isX N v))] =
        evP ρ [(mulQ c (mulQ d (h [(oneQ, n.filter (isX N))])), m ++ n.filter (fun v => !isX N v))]
      rw [f1, f2]
      show ratR.add (ratR.mul (ratR.mul (ratR.mul c d) (h [(oneQ, n.filter (isX N))])) (evMono ρ (m ++ n.filter (fun v => !isX N v)))) ratR.zero =
        ratR.add (ratR.mul (ratR.mul c (ratR.mul d (h [(oneQ, n.filter (isX N))]))) (evMono ρ (m ++ n.filter (fun v => !isX N v)))) ratR.zero
      lib_ring
    rw [scale_app, evP_add, evP_add, partH_scale N h c m hm r ρ, e1]

/-- **the partial integral commutes with factors free of the first matrix** -/
theorem partH_mul (N : Nat) (h : MP → Q) (F : MP) : ∀ r : MP, (∀ t, t ∈ r → NoX N t.2) →
    PEq (partH N h (mpMul r F)) (mpMul r (partH N h F))
  | [], _ => fun _ => rfl
  | (c, m) :: r, hr => fun ρ => by
    show evP ρ (partH N h (mpAdd (mpScale c m F) (mpMul r F))) = evP ρ (mpAdd (mpScale c m (partH N h F)) (mpMul r (partH N h F)))
    rw [partH_app, evP_add, evP_add, partH_scale N h c m (hr (c, m) (List.Mem.head _)) F ρ,
      partH_mul N h F r (fun t ht => hr t (List.Mem.tail _ ht)) ρ]

end Open.YangMillsC.IdAlg

#print axioms Open.YangMillsC.IdAlg.peq_refl
#print axioms Open.YangMillsC.IdAlg.InId_mul
#print axioms Open.YangMillsC.IdAlg.InId_scale
#print axioms Open.YangMillsC.IdAlg.InId_sub
#print axioms Open.YangMillsC.IdAlg.InId_peq
#print axioms Open.YangMillsC.IdAlg.mono_diff
#print axioms Open.YangMillsC.IdAlg.subst_diff
#print axioms Open.YangMillsC.IdAlg.app_assoc
#print axioms Open.YangMillsC.IdAlg.partH_app
#print axioms Open.YangMillsC.IdAlg.scale_app
#print axioms Open.YangMillsC.IdAlg.filter_app
#print axioms Open.YangMillsC.IdAlg.filter_none
#print axioms Open.YangMillsC.IdAlg.filter_all
#print axioms Open.YangMillsC.IdAlg.partH_scale
#print axioms Open.YangMillsC.IdAlg.partH_mul
