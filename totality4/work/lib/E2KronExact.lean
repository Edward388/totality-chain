/-
  lib/E2KronExact.lean — T46 shared library, cycle 729 (G620a): flat-index expansion of e2(A⊗B).

    flat2     Σ_{p,q < Mn} F p q = Σ_a Σ_b Σ_a' Σ_b' F (aM+b) (a'M+b')
    e2_flat   e2(fl(A⊗B)) = Σ_{a,b,a',b'} ([a<a'] + [a=a'][b<b'])·(A_aa B_bb A_a'a' B_b'b' − A_aa' B_bb' A_a'a B_b'b)
  Lean 4 core only, no axioms.
-/
import lib.SymSplit
import lib.E2Minors
import lib.KronDetGen

namespace LibE2KronExact
open DetChain LibRing LibSum LibLegSum LibDivModOwn LibSymSplit

variable {R : Type} (K : CRing R)

theorem flat2 (M n : Nat) (F : Nat → Nat → R) :
    sum (toSemi K) (fun p => sum (toSemi K) (fun q => F p q) (rng (M * n))) (rng (M * n))
      = sum (toSemi K) (fun a => sum (toSemi K) (fun b => sum (toSemi K) (fun a' => sum (toSemi K) (fun b' =>
          F (a * M + b) (a' * M + b')) (rng M)) (rng n)) (rng M)) (rng n) := by
  rw [LibKronDetGen.flat_sum K M _ n]
  apply sum_ext (toSemi K); intro a; apply sum_ext (toSemi K); intro b
  exact LibKronDetGen.flat_sum K M _ n

abbrev G (A B : Nat → Nat → R) (a b a' b' : Nat) : R :=
  K.mul (K.add (Ilt K a a') (K.mul (Ieq K a a') (Ilt K b b')))
    (K.add (K.mul (K.mul (A a a) (B b b)) (K.mul (A a' a') (B b' b'))) (K.neg (K.mul (K.mul (A a a') (B b b')) (K.mul (A a' a) (B b' b)))))

theorem e2_flat (n m' : Nat) (A B : Nat → Nat → R) :
    LibCharQuad.e2 K ((m' + 1) * n) (LibKronDetGen.fl (m' + 1) (LibKron.kron K A B))
      = sum (toSemi K) (fun a => sum (toSemi K) (fun b => sum (toSemi K) (fun a' => sum (toSemi K) (fun b' =>
          G K A B a b a' b') (rng (m' + 1))) (rng n)) (rng (m' + 1))) (rng n) := by
  rw [LibE2Minors.e2_minors]
  unfold LibE2Minors.S2m
  rw [flat2]
  apply sum_ext (toSemi K); intro a
  apply sum_ext_mem (toSemi K); intro b hb
  apply sum_ext (toSemi K); intro a'
  apply sum_ext_mem (toSemi K); intro b' hb'
  have hb1 := LibBinom.mem_rng hb
  have hb2 := LibBinom.mem_rng hb'
  rw [show indK (toSemi K) (decide (a * (m' + 1) + b < a' * (m' + 1) + b')) = K.add (Ilt K a a') (K.mul (Ieq K a a') (Ilt K b b'))
    from lexI K (m' + 1) a b a' b' hb1 hb2]
  unfold LibE2Minors.m2
  show K.mul (K.add (Ilt K a a') (K.mul (Ieq K a a') (Ilt K b b'))) (K.add (K.mul (K.mul (A (dm (m' + 1) (a * (m' + 1) + b)).1 (dm (m' + 1) (a * (m' + 1) + b)).1) (B (dm (m' + 1) (a * (m' + 1) + b)).2 (dm (m' + 1) (a * (m' + 1) + b)).2))
      (K.mul (A (dm (m' + 1) (a' * (m' + 1) + b')).1 (dm (m' + 1) (a' * (m' + 1) + b')).1) (B (dm (m' + 1) (a' * (m' + 1) + b')).2 (dm (m' + 1) (a' * (m' + 1) + b')).2)))
      (K.neg (K.mul (K.mul (A (dm (m' + 1) (a * (m' + 1) + b)).1 (dm (m' + 1) (a' * (m' + 1) + b')).1) (B (dm (m' + 1) (a * (m' + 1) + b)).2 (dm (m' + 1) (a' * (m' + 1) + b')).2))
        (K.mul (A (dm (m' + 1) (a' * (m' + 1) + b')).1 (dm (m' + 1) (a * (m' + 1) + b)).1) (B (dm (m' + 1) (a' * (m' + 1) + b')).2 (dm (m' + 1) (a * (m' + 1) + b)).2))))) = _
  rw [dm_spec m' a b hb1, dm_spec m' a' b' hb2]

abbrev SS (l1 l2 : List Nat) (F : Nat → Nat → R) : R := sum (toSemi K) (fun x => sum (toSemi K) (fun y => F x y) l2) l1

theorem SS_add (l1 l2 : List Nat) (F H : Nat → Nat → R) : SS K l1 l2 (fun x y => K.add (F x y) (H x y)) = K.add (SS K l1 l2 F) (SS K l1 l2 H) := by
  have add2 : ∀ (f g : Nat → R) (l : List Nat), sum (toSemi K) (fun x => K.add (f x) (g x)) l = K.add (sum (toSemi K) f l) (sum (toSemi K) g l) :=
    fun f g l => LibSum.sum_add (toSemi K) f g l
  show sum (toSemi K) (fun x => sum (toSemi K) (fun y => K.add (F x y) (H x y)) l2) l1
    = K.add (sum (toSemi K) (fun x => sum (toSemi K) (fun y => F x y) l2) l1) (sum (toSemi K) (fun x => sum (toSemi K) (fun y => H x y) l2) l1)
  rw [sum_ext (toSemi K) _ _ (fun x => add2 _ _ l2) l1, add2]

theorem SS_mul (l1 l2 : List Nat) (c : R) (F : Nat → Nat → R) : SS K l1 l2 (fun x y => K.mul c (F x y)) = K.mul c (SS K l1 l2 F) := by
  have mul2 : ∀ (f : Nat → R) (l : List Nat), sum (toSemi K) (fun x => K.mul c (f x)) l = K.mul c (sum (toSemi K) f l) :=
    fun f l => (mul_sum (toSemi K) c f l).symm
  show sum (toSemi K) (fun x => sum (toSemi K) (fun y => K.mul c (F x y)) l2) l1 = K.mul c (sum (toSemi K) (fun x => sum (toSemi K) (fun y => F x y) l2) l1)
  rw [sum_ext (toSemi K) _ _ (fun x => mul2 _ l2) l1, mul2]

theorem SS_neg (l1 l2 : List Nat) (F : Nat → Nat → R) : SS K l1 l2 (fun x y => K.neg (F x y)) = K.neg (SS K l1 l2 F) := by
  show sum (toSemi K) (fun x => sum (toSemi K) (fun y => K.neg (F x y)) l2) l1 = K.neg (sum (toSemi K) (fun x => sum (toSemi K) (fun y => F x y) l2) l1)
  rw [sum_ext (toSemi K) _ _ (fun x => LibSum.sum_neg K _ l2) l1]
  exact LibSum.sum_neg K _ l1

theorem SS_prod (l1 l2 : List Nat) (f g : Nat → R) : SS K l1 l2 (fun x y => K.mul (f x) (g y)) = K.mul (sum (toSemi K) f l1) (sum (toSemi K) g l2) := by
  show sum (toSemi K) (fun x => sum (toSemi K) (fun y => K.mul (f x) (g y)) l2) l1 = _
  refine Eq.trans (sum_ext (toSemi K) _ (fun x => K.mul (f x) (sum (toSemi K) g l2)) (fun x => (mul_sum (toSemi K) (f x) g l2).symm) l1) ?_
  exact (LibSum.sum_mul (toSemi K) _ f l1).symm

theorem SS_mulr (l1 l2 : List Nat) (c : R) (F : Nat → Nat → R) : SS K l1 l2 (fun x y => K.mul (F x y) c) = K.mul (SS K l1 l2 F) c := by
  have : SS K l1 l2 (fun x y => K.mul (F x y) c) = SS K l1 l2 (fun x y => K.mul c (F x y)) :=
    sum_ext (toSemi K) _ _ (fun x => sum_ext (toSemi K) _ _ (fun y => by show K.mul (F x y) c = K.mul c (F x y); generalize F x y = z; lib_ring) _) _
  rw [this, SS_mul]; generalize SS K l1 l2 F = z; lib_ring

theorem Ieq_collapse (n : Nat) (g : Nat → Nat → R) :
    SS K (rng n) (rng n) (fun a a' => K.mul (Ieq K a a') (g a a')) = sum (toSemi K) (fun a => g a a) (rng n) :=
  sum_ext_mem (toSemi K) _ _ _ (fun a ha => diag_pick K g n a (LibBinom.mem_rng ha))

theorem SS_congr (l1 l2 : List Nat) (F H : Nat → Nat → R) (h : ∀ x y, F x y = H x y) : SS K l1 l2 F = SS K l1 l2 H :=
  sum_ext (toSemi K) _ _ (fun x => sum_ext (toSemi K) _ _ (fun y => h x y) _) _

/-- **e2(A⊗B) = D_A (tr B)² − O_A Σ B_bb'B_b'b + (Σ A_aa²) e2(B).** -/
theorem e2_kron_parts (n m' : Nat) (A B : Nat → Nat → R) :
    LibCharQuad.e2 K ((m' + 1) * n) (LibKronDetGen.fl (m' + 1) (LibKron.kron K A B))
      = K.add (K.add (K.mul (SS K (rng n) (rng n) (fun a a' => K.mul (Ilt K a a') (K.mul (A a a) (A a' a'))))
                            (K.mul (sum (toSemi K) (fun b => B b b) (rng (m' + 1))) (sum (toSemi K) (fun b => B b b) (rng (m' + 1)))))
                     (K.neg (K.mul (SS K (rng n) (rng n) (fun a a' => K.mul (Ilt K a a') (K.mul (A a a') (A a' a))))
                                   (SS K (rng (m' + 1)) (rng (m' + 1)) (fun b b' => K.mul (B b b') (B b' b))))))
          (K.mul (sum (toSemi K) (fun a => K.mul (A a a) (A a a)) (rng n)) (LibCharQuad.e2 K (m' + 1) B)) := by
  let L := rng (m' + 1)
  let tB := sum (toSemi K) (fun b => B b b) L
  let T2 := SS K L L (fun b b' => K.mul (B b b') (B b' b))
  let U1 := SS K L L (fun b b' => K.mul (Ilt K b b') (K.mul (B b b) (B b' b')))
  let U2 := SS K L L (fun b b' => K.mul (Ilt K b b') (K.mul (B b b') (B b' b)))
  rw [e2_flat]
  rw [sum_ext (toSemi K) _ (fun a => SS K (rng n) L (fun a' b => sum (toSemi K) (fun b' => G K A B a b a' b') L))
    (fun a => sum_swap (toSemi K) _ _ _) (rng n)]
  have inner : ∀ a a', SS K L L (fun b b' => G K A B a b a' b')
      = K.add (K.add (K.mul (K.mul (Ilt K a a') (K.mul (A a a) (A a' a'))) (K.mul tB tB)) (K.neg (K.mul (K.mul (Ilt K a a') (K.mul (A a a') (A a' a))) T2)))
          (K.add (K.mul (K.mul (Ieq K a a') (K.mul (A a a) (A a' a'))) U1) (K.neg (K.mul (K.mul (Ieq K a a') (K.mul (A a a') (A a' a))) U2))) := by
    intro a a'
    rw [SS_congr K L L _ (fun b b' => K.add
        (K.add (K.mul (K.mul (Ilt K a a') (K.mul (A a a) (A a' a'))) (K.mul (B b b) (B b' b')))
               (K.neg (K.mul (K.mul (Ilt K a a') (K.mul (A a a') (A a' a))) (K.mul (B b b') (B b' b)))))
        (K.add (K.mul (K.mul (Ieq K a a') (K.mul (A a a) (A a' a'))) (K.mul (Ilt K b b') (K.mul (B b b) (B b' b'))))
               (K.neg (K.mul (K.mul (Ieq K a a') (K.mul (A a a') (A a' a))) (K.mul (Ilt K b b') (K.mul (B b b') (B b' b)))))))
      (fun b b' => by
        show K.mul (K.add (Ilt K a a') (K.mul (Ieq K a a') (Ilt K b b'))) _ = _
        generalize Ilt K a a' = i1; generalize Ieq K a a' = i2; generalize Ilt K b b' = i3
        generalize A a a = x1; generalize A a' a' = x2; generalize A a a' = x3; generalize A a' a = x4
        generalize B b b = y1; generalize B b' b' = y2; generalize B b b' = y3; generalize B b' b = y4; lib_ring)]
    rw [SS_add, SS_add, SS_add, SS_neg, SS_neg, SS_mul, SS_mul, SS_mul, SS_mul, SS_prod]
  rw [sum_ext (toSemi K) _ _ (fun a => sum_ext (toSemi K) _ _ (fun a' => inner a a') (rng n)) (rng n)]
  show SS K (rng n) (rng n) (fun a a' => K.add (K.add (K.mul (K.mul (Ilt K a a') (K.mul (A a a) (A a' a'))) (K.mul tB tB)) (K.neg (K.mul (K.mul (Ilt K a a') (K.mul (A a a') (A a' a))) T2)))
          (K.add (K.mul (K.mul (Ieq K a a') (K.mul (A a a) (A a' a'))) U1) (K.neg (K.mul (K.mul (Ieq K a a') (K.mul (A a a') (A a' a))) U2)))) = _
  rw [SS_add, SS_add, SS_add, SS_neg, SS_neg, SS_mulr, SS_mulr]
  rw [SS_congr K _ _ (fun a a' => K.mul (K.mul (Ieq K a a') (K.mul (A a a) (A a' a'))) U1) (fun a a' => K.mul (Ieq K a a') (K.mul (K.mul (A a a) (A a' a')) U1))
      (fun a a' => by generalize Ieq K a a' = i; generalize K.mul (A a a) (A a' a') = z; lib_ring),
    SS_congr K _ _ (fun a a' => K.mul (K.mul (Ieq K a a') (K.mul (A a a') (A a' a))) U2) (fun a a' => K.mul (Ieq K a a') (K.mul (K.mul (A a a') (A a' a)) U2))
      (fun a a' => by generalize Ieq K a a' = i; generalize K.mul (A a a') (A a' a) = z; lib_ring),
    Ieq_collapse, Ieq_collapse]
  have he2 : LibCharQuad.e2 K (m' + 1) B = K.add U1 (K.neg U2) := by
    rw [LibE2Minors.e2_minors]
    show SS K L L (fun b b' => K.mul (indK (toSemi K) (decide (b < b'))) (LibE2Minors.m2 K B b b')) = _
    rw [SS_congr K L L _ (fun b b' => K.add (K.mul (Ilt K b b') (K.mul (B b b) (B b' b'))) (K.neg (K.mul (Ilt K b b') (K.mul (B b b') (B b' b)))))
      (fun b b' => by
        show K.mul (Ilt K b b') (K.add (K.mul (B b b) (B b' b')) (K.neg (K.mul (B b b') (B b' b)))) = _
        generalize Ilt K b b' = i; generalize B b b = y1; generalize B b' b' = y2; generalize B b b' = y3; generalize B b' b = y4; lib_ring),
      SS_add, SS_neg]
  rw [he2]
  have e1 : sum (toSemi K) (fun a => K.mul (K.mul (A a a) (A a a)) U1) (rng n) = K.mul (sum (toSemi K) (fun a => K.mul (A a a) (A a a)) (rng n)) U1 :=
    (LibSum.sum_mul (toSemi K) U1 _ _).symm
  have e2' : sum (toSemi K) (fun a => K.mul (K.mul (A a a) (A a a)) U2) (rng n) = K.mul (sum (toSemi K) (fun a => K.mul (A a a) (A a a)) (rng n)) U2 :=
    (LibSum.sum_mul (toSemi K) U2 _ _).symm
  rw [e1, e2']
  change _ = K.add (K.add (K.mul (SS K (rng n) (rng n) (fun a a' => K.mul (Ilt K a a') (K.mul (A a a) (A a' a')))) (K.mul tB tB))
      (K.neg (K.mul (SS K (rng n) (rng n) (fun a a' => K.mul (Ilt K a a') (K.mul (A a a') (A a' a)))) T2)))
      (K.mul (sum (toSemi K) (fun a => K.mul (A a a) (A a a)) (rng n)) (K.add U1 (K.neg U2)))
  generalize SS K (rng n) (rng n) (fun a a' => K.mul (Ilt K a a') (K.mul (A a a) (A a' a'))) = Da
  generalize SS K (rng n) (rng n) (fun a a' => K.mul (Ilt K a a') (K.mul (A a a') (A a' a))) = Oa
  generalize sum (toSemi K) (fun a => K.mul (A a a) (A a a)) (rng n) = Sq
  generalize U1 = u1; generalize U2 = u2; generalize T2 = t2; generalize tB = tb
  lib_ring

end LibE2KronExact

#print axioms LibE2KronExact.e2_flat
#print axioms LibE2KronExact.e2_kron_parts

#print axioms LibE2KronExact.flat2
#print axioms LibE2KronExact.SS_add
#print axioms LibE2KronExact.SS_mul
#print axioms LibE2KronExact.SS_neg
#print axioms LibE2KronExact.SS_prod
#print axioms LibE2KronExact.SS_mulr
#print axioms LibE2KronExact.Ieq_collapse
#print axioms LibE2KronExact.SS_congr
