/-
  lib/acc/AccCWMul.lean — T46 shared library (P vs NP cell 5' round 1691, route (u1) step 3). Products of
  polynomials in term-list form (AccCWDeg.evalP): mulT multiplies two terms (coefficients multiply, exponent lists
  add entrywise by zipAdd), mulPP P Q = all products. Evaluation is multiplicative (evalP_mul) and the degree bound
  adds (DegLe P k D → DegLe Q k E → DegLe (mulPP P Q) k (D + E), deg_mul), with DegLe P k D = every term has k
  exponents and total degree ≤ D.
    pw_add', zipAdd, len_zip, esum_zip, mono_zip, mulT, mulPP, evalP_app, evalP_mapT, evalP_mul, DegLe, deg_app,
    deg_mul
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCWDeg

namespace LibAccCWMul
open DetChain LibRing LibSum LibSemi LibPoly LibAccCWMulti LibAccCWDeg

def zipAdd : List Nat → List Nat → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | e :: es, f :: fs => (e + f) :: zipAdd es fs

theorem len_zip : ∀ (es fs : List Nat), es.length = fs.length → (zipAdd es fs).length = es.length
  | [], _, _ => rfl
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: es, _ :: fs, h => by
    show (zipAdd es fs).length + 1 = es.length + 1
    rw [len_zip es fs (Nat.succ.inj h)]

theorem esum_zip : ∀ (es fs : List Nat), es.length = fs.length → esum (zipAdd es fs) = esum es + esum fs
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | e :: es, f :: fs, h => by
    show (e + f) + esum (zipAdd es fs) = (e + esum es) + (f + esum fs)
    rw [esum_zip es fs (Nat.succ.inj h)]
    generalize esum es = a; generalize esum fs = b
    rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc f a b, Nat.add_comm f a, Nat.add_assoc a f b]

variable {R : Type} [DecidableEq R] (K : CRing R)

omit [DecidableEq R] in
theorem pw_add' (x : R) (a : Nat) : ∀ b, pw K x (a + b) = K.mul (pw K x a) (pw K x b)
  | 0 => by show pw K x a = K.mul (pw K x a) K.one; lib_ring
  | b + 1 => by
    show K.mul (pw K x (a + b)) x = K.mul (pw K x a) (K.mul (pw K x b) x)
    rw [pw_add' x a b]; lib_ring

omit [DecidableEq R] in
theorem mono_zip : ∀ (es fs : List Nat) (xs : List R), es.length = fs.length →
    mono K (zipAdd es fs) xs = K.mul (mono K es xs) (mono K fs xs)
  | [], [], _, _ => by show K.one = K.mul K.one K.one; lib_ring
  | [], _ :: _, _, h => Nat.noConfusion h
  | _ :: _, [], _, h => Nat.noConfusion h
  | _ :: _, _ :: _, [], _ => by show K.one = K.mul K.one K.one; lib_ring
  | e :: es, f :: fs, a :: xs, h => by
    show K.mul (pw K a (e + f)) (mono K (zipAdd es fs) xs) =
      K.mul (K.mul (pw K a e) (mono K es xs)) (K.mul (pw K a f) (mono K fs xs))
    rw [mono_zip es fs xs (Nat.succ.inj h), pw_add' K a e f]
    generalize pw K a e = u; generalize pw K a f = v
    generalize mono K es xs = s; generalize mono K fs xs = w
    lib_ring

def mulT (t u : R × List Nat) : R × List Nat := (K.mul t.1 u.1, zipAdd t.2 u.2)

def mulPP (Q : List (R × List Nat)) : List (R × List Nat) → List (R × List Nat)
  | [] => []
  | t :: Ps => Q.map (mulT K t) ++ mulPP Q Ps

omit [DecidableEq R] in
theorem evalP_app (l m : List (R × List Nat)) (xs : List R) :
    evalP K (l ++ m) xs = K.add (evalP K l xs) (evalP K m xs) :=
  sum_append (toSemi K) _ l m

/-- DegLe P k D: every term has k exponents and total degree ≤ D. -/
def DegLe (P : List (R × List Nat)) (k D : Nat) : Prop := ∀ t, t ∈ P → t.2.length = k ∧ esum t.2 ≤ D

omit [DecidableEq R] in
theorem evalP_mapT (t : R × List Nat) (Q : List (R × List Nat)) (k : Nat) (hQ : ∀ u, u ∈ Q → u.2.length = k)
    (ht : t.2.length = k) (xs : List R) :
    evalP K (Q.map (mulT K t)) xs = K.mul (K.mul t.1 (mono K t.2 xs)) (evalP K Q xs) := by
  show sum (toSemi K) (fun u => K.mul u.1 (mono K u.2 xs)) (Q.map (mulT K t)) = _
  rw [sum_map]
  show _ = K.mul (K.mul t.1 (mono K t.2 xs)) (sum (toSemi K) (fun u => K.mul u.1 (mono K u.2 xs)) Q)
  refine Eq.trans ?_ (mul_sum (toSemi K) (K.mul t.1 (mono K t.2 xs)) (fun u => K.mul u.1 (mono K u.2 xs)) Q).symm
  apply sum_ext_mem (toSemi K)
  intro u hu
  show K.mul (K.mul t.1 u.1) (mono K (zipAdd t.2 u.2) xs) = K.mul (K.mul t.1 (mono K t.2 xs)) (K.mul u.1 (mono K u.2 xs))
  rw [mono_zip K t.2 u.2 xs (by rw [ht, hQ u hu])]
  generalize t.1 = c; generalize u.1 = d
  generalize mono K t.2 xs = s; generalize mono K u.2 xs = w
  lib_ring

omit [DecidableEq R] in
/-- **evaluation is multiplicative.** -/
theorem evalP_mul (Q : List (R × List Nat)) (k : Nat) (hQ : ∀ u, u ∈ Q → u.2.length = k) (xs : List R) :
    ∀ Ps : List (R × List Nat), (∀ t, t ∈ Ps → t.2.length = k) →
      evalP K (mulPP K Q Ps) xs = K.mul (evalP K Ps xs) (evalP K Q xs)
  | [], _ => by show K.zero = K.mul K.zero (evalP K Q xs); lib_ring
  | t :: Ps, hP => by
    show evalP K (Q.map (mulT K t) ++ mulPP K Q Ps) xs =
      K.mul (K.add (K.mul t.1 (mono K t.2 xs)) (evalP K Ps xs)) (evalP K Q xs)
    rw [evalP_app, evalP_mapT K t Q k hQ (hP t (List.Mem.head _)) xs,
      evalP_mul Q k hQ xs Ps (fun u hu => hP u (List.Mem.tail _ hu))]
    generalize K.mul t.1 (mono K t.2 xs) = a; generalize evalP K Ps xs = b; generalize evalP K Q xs = c
    lib_ring

omit [DecidableEq R] in
theorem deg_app (l m : List (R × List Nat)) (k D : Nat) (hl : DegLe l k D) (hm : DegLe m k D) :
    DegLe (l ++ m) k D := by
  induction l with
  | nil => exact hm
  | cons a l ih =>
    intro t ht
    cases ht with
    | head => exact hl a (List.Mem.head _)
    | tail _ h => exact ih (fun u hu => hl u (List.Mem.tail _ hu)) t h

omit [DecidableEq R] in
theorem deg_map (t : R × List Nat) (Q : List (R × List Nat)) (k D E : Nat) (ht : t.2.length = k ∧ esum t.2 ≤ D)
    (hQ : DegLe Q k E) : DegLe (Q.map (mulT K t)) k (D + E) := by
  induction Q with
  | nil => intro u hu; cases hu
  | cons a Q ih =>
    intro u hu
    cases hu with
    | head =>
      have ⟨ha1, ha2⟩ := hQ a (List.Mem.head _)
      have hl : t.2.length = a.2.length := by rw [ht.1, ha1]
      refine ⟨?_, ?_⟩
      · show (zipAdd t.2 a.2).length = k
        rw [len_zip t.2 a.2 hl]; exact ht.1
      · show esum (zipAdd t.2 a.2) ≤ D + E
        rw [esum_zip t.2 a.2 hl]; exact Nat.add_le_add ht.2 ha2
    | tail _ h => exact ih (fun v hv => hQ v (List.Mem.tail _ hv)) u h

omit [DecidableEq R] in
/-- **degrees add under multiplication.** -/
theorem deg_mul (Q : List (R × List Nat)) (k D E : Nat) (hQ : DegLe Q k E) :
    ∀ Ps : List (R × List Nat), DegLe Ps k D → DegLe (mulPP K Q Ps) k (D + E)
  | [], _ => fun _ h => nomatch h
  | t :: Ps, hP => deg_app _ _ k (D + E) (deg_map K t Q k D E (hP t (List.Mem.head _)) hQ)
      (deg_mul Q k D E hQ Ps (fun u hu => hP u (List.Mem.tail _ hu)))

end LibAccCWMul

#print axioms LibAccCWMul.len_zip
#print axioms LibAccCWMul.esum_zip
#print axioms LibAccCWMul.pw_add'
#print axioms LibAccCWMul.mono_zip
#print axioms LibAccCWMul.evalP_app
#print axioms LibAccCWMul.evalP_mapT
#print axioms LibAccCWMul.evalP_mul
#print axioms LibAccCWMul.deg_app
#print axioms LibAccCWMul.deg_map
#print axioms LibAccCWMul.deg_mul
