/-
  bsd/HomScale2.lean — BSD goal T39F-E1c-4 (second piece): a bihomogeneous integer polynomial of degree (d₁, d₂) in
  the first a variables and the rest (stmt/bsdf/Sha.BiHomog), evaluated in any commutative ring at
  (t·x, u·y), is t^d₁ u^d₂ times its value at (x, y). With bsd/HomScale this carries a cover of E × C checked at
  one pair of representatives to every pair of representatives.
    mono_nil                monoG of no exponents is 1
    mono_bi                 m(t·x, u·y) = t^|m₁| u^|m₂| m(x, y)   (m₁, m₂ the first a exponents and the rest)
    fold_bi, eval_bi        evalG of a BiHomog a d₁ d₂ polynomial
  Lean 4 core plus bsd/HomScale. Proofs by hand.
-/
import bsd.HomScale

namespace HomScale2
open Open.BSDF Open.RQ LibRing DetChain HomScale

theorem mono_nil {R : Type} (K : CRing R) : ∀ xs : List R, monoG K.mul K.one [] xs = K.one
  | [] => rfl
  | _ :: _ => rfl

theorem len_map {R : Type} (f : R → R) : ∀ l : List R, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

/-- **Monomials scale by the two partial degrees.** -/
theorem mono_bi {R : Type} (K : CRing R) (t u : R) (xs2 : List R) :
    ∀ (a : Nat) (es : List Nat) (xs1 : List R), xs1.length = a → es.length ≤ a + xs2.length →
      monoG K.mul K.one es (xs1.map (K.mul t) ++ xs2.map (K.mul u))
        = K.mul (K.mul (powG K.mul K.one t (sumL (takeN a es))) (powG K.mul K.one u (sumL (dropN a es))))
            (monoG K.mul K.one es (xs1 ++ xs2))
  | _, [], _, _, _ => by
    rw [mono_nil, mono_nil]
    show K.one = K.mul (K.mul (powG K.mul K.one t (sumL (takeN _ []))) (powG K.mul K.one u (sumL (dropN _ [])))) K.one
    have e1 : ∀ a : Nat, takeN a ([] : List Nat) = [] := fun a => by cases a <;> rfl
    have e2 : ∀ a : Nat, dropN a ([] : List Nat) = [] := fun a => by cases a <;> rfl
    rw [e1, e2]
    show K.one = K.mul (K.mul K.one K.one) K.one
    lib_ring
  | 0, e :: es, [], _, h => by
    show monoG K.mul K.one (e :: es) (xs2.map (K.mul u))
      = K.mul (K.mul (powG K.mul K.one t 0) (powG K.mul K.one u (sumL (e :: es)))) (monoG K.mul K.one (e :: es) xs2)
    rw [mono_scale K u (e :: es) xs2 (by rw [Nat.zero_add] at h; exact h)]
    show K.mul (powG K.mul K.one u (sumL (e :: es))) (monoG K.mul K.one (e :: es) xs2)
      = K.mul (K.mul K.one (powG K.mul K.one u (sumL (e :: es)))) (monoG K.mul K.one (e :: es) xs2)
    generalize powG K.mul K.one u (sumL (e :: es)) = P
    generalize monoG K.mul K.one (e :: es) xs2 = Q
    lib_ring
  | _ + 1, _ :: _, [], hl, _ => Nat.noConfusion hl
  | 0, _ :: _, _ :: _, hl, _ => Nat.noConfusion hl
  | a + 1, e :: es, x :: xs1, hl, h => by
    have hl' : xs1.length = a := Nat.succ.inj hl
    have h' : es.length ≤ a + xs2.length := by
      have h2 : es.length + 1 ≤ a + xs2.length + 1 := by
        rw [add_succ_comm'] at h
        exact h
      exact Nat.le_of_succ_le_succ h2
    show K.mul (powG K.mul K.one (K.mul t x) e) (monoG K.mul K.one es (xs1.map (K.mul t) ++ xs2.map (K.mul u)))
      = K.mul (K.mul (powG K.mul K.one t (e + sumL (takeN a es))) (powG K.mul K.one u (sumL (dropN a es))))
          (K.mul (powG K.mul K.one x e) (monoG K.mul K.one es (xs1 ++ xs2)))
    rw [mono_bi K t u xs2 a es xs1 hl' h', pow_mul K t x e, pow_add K t (sumL (takeN a es)) e]
    generalize powG K.mul K.one t e = P1
    generalize powG K.mul K.one x e = P2
    generalize powG K.mul K.one t (sumL (takeN a es)) = P3
    generalize powG K.mul K.one u (sumL (dropN a es)) = P4
    generalize monoG K.mul K.one es (xs1 ++ xs2) = P5
    lib_ring
where
  add_succ_comm' : ∀ {p q : Nat}, p + 1 + q = p + q + 1 := fun {p q} => by
    induction q with
    | zero => rfl
    | succ q ih => exact congrArg Nat.succ ih

theorem take_sum (a : Nat) (l : List Nat) : sumN (takeN a l) = sumL (takeN a l) := sumN_eq _

theorem drop_sum (a : Nat) (l : List Nat) : sumN (dropN a l) = sumL (dropN a l) := sumN_eq _

theorem fold_bi {R : Type} (K : CRing R) (oI : Int → R) (t u : R) (a d1 d2 : Nat) (xs1 xs2 : List R)
    (h1 : xs1.length = a) :
    ∀ (p : IPoly) (s : R), (∀ m, m ∈ p → (sumN (takeN a m.2) = d1 ∧ sumN (dropN a m.2) = d2) ∧
        m.2.length ≤ a + xs2.length) →
      p.foldl (fun s m => K.add s (K.mul (oI m.1) (monoG K.mul K.one m.2 (xs1.map (K.mul t) ++ xs2.map (K.mul u)))))
          (K.mul (K.mul (powG K.mul K.one t d1) (powG K.mul K.one u d2)) s)
        = K.mul (K.mul (powG K.mul K.one t d1) (powG K.mul K.one u d2))
            (p.foldl (fun s m => K.add s (K.mul (oI m.1) (monoG K.mul K.one m.2 (xs1 ++ xs2)))) s)
  | [], _, _ => rfl
  | m :: p, s, h => by
    have hm := h m (List.Mem.head _)
    show p.foldl (fun s m => K.add s (K.mul (oI m.1) (monoG K.mul K.one m.2 (xs1.map (K.mul t) ++ xs2.map (K.mul u)))))
          (K.add (K.mul (K.mul (powG K.mul K.one t d1) (powG K.mul K.one u d2)) s)
            (K.mul (oI m.1) (monoG K.mul K.one m.2 (xs1.map (K.mul t) ++ xs2.map (K.mul u)))))
        = K.mul (K.mul (powG K.mul K.one t d1) (powG K.mul K.one u d2))
            (p.foldl (fun s m => K.add s (K.mul (oI m.1) (monoG K.mul K.one m.2 (xs1 ++ xs2))))
              (K.add s (K.mul (oI m.1) (monoG K.mul K.one m.2 (xs1 ++ xs2)))))
    rw [mono_bi K t u xs2 a m.2 xs1 h1 hm.2, ← take_sum, ← drop_sum, hm.1.1, hm.1.2]
    have e : K.add (K.mul (K.mul (powG K.mul K.one t d1) (powG K.mul K.one u d2)) s)
          (K.mul (oI m.1) (K.mul (K.mul (powG K.mul K.one t d1) (powG K.mul K.one u d2))
            (monoG K.mul K.one m.2 (xs1 ++ xs2))))
        = K.mul (K.mul (powG K.mul K.one t d1) (powG K.mul K.one u d2))
            (K.add s (K.mul (oI m.1) (monoG K.mul K.one m.2 (xs1 ++ xs2)))) := by
      generalize K.mul (powG K.mul K.one t d1) (powG K.mul K.one u d2) = T
      generalize oI m.1 = c
      generalize monoG K.mul K.one m.2 (xs1 ++ xs2) = M0
      lib_ring
    rw [e]
    exact fold_bi K oI t u a d1 d2 xs1 xs2 h1 p _ (fun m' h' => h m' (List.Mem.tail _ h'))

/-- **A bihomogeneous polynomial scales by t^d₁ u^d₂.** -/
theorem eval_bi {R : Type} (K : CRing R) (oI : Int → R) (t u : R) (a d1 d2 : Nat) (xs1 xs2 : List R)
    (p : IPoly) (h1 : xs1.length = a) (hH : BiHomog a p d1 d2) (hl : ∀ m, m ∈ p → m.2.length ≤ a + xs2.length) :
    evalG K.add K.mul K.zero K.one oI p (xs1.map (K.mul t) ++ xs2.map (K.mul u))
      = K.mul (K.mul (powG K.mul K.one t d1) (powG K.mul K.one u d2))
          (evalG K.add K.mul K.zero K.one oI p (xs1 ++ xs2)) := by
  have e0 : K.mul (K.mul (powG K.mul K.one t d1) (powG K.mul K.one u d2)) K.zero = K.zero := by
    generalize K.mul (powG K.mul K.one t d1) (powG K.mul K.one u d2) = T
    lib_ring
  have f := fold_bi K oI t u a d1 d2 xs1 xs2 h1 p K.zero (fun m h => ⟨hH m h, hl m h⟩)
  rw [e0] at f
  exact f

end HomScale2

#print axioms HomScale2.mono_nil
#print axioms HomScale2.len_map
#print axioms HomScale2.mono_bi
#print axioms HomScale2.take_sum
#print axioms HomScale2.drop_sum
#print axioms HomScale2.fold_bi
#print axioms HomScale2.eval_bi
