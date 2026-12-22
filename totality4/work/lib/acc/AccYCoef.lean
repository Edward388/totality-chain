/-
  lib/acc/AccYCoef.lean — T46 shared library, P vs NP cell 5' (round 228, route (ii): Smolensky counting): coefficient
  lists of ±1-multilinear polynomials modulo 3. cl k d p lists the residues r3 of the coefficients of the monomials of
  degree < d (shifted degree bound DegZ); its length nm k d does not depend on p (len_cl), its entries lie in {0,1,2}
  so it is a member of allV (nm k d) (cl_mem). The reader mkR rebuilds a polynomial from such a list, and for p with
  DegZ k d p the rebuilt polynomial is coefficientwise congruent to p (mkR_cl), so it has the same values modulo 3
  (ev_congP). Hence a polynomial of shifted degree d is determined modulo 3 by an element of allV (nm k d).
    CongP, cong_add, cong_mulL, ev_congP, cl, nm, lenN, len_cl, mkR, degZ_unpair, appN_assoc, mkR_cl, memN_or, mem_cl,
    mem_mapc, mem_appL, mem_appR, memV, cl_mem
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccResid3

namespace LibAccYCoef
open LibAccModOrQ LibAccYBasis LibAccYDeg LibAccYSplit LibAccSurjCount LibAccResid3

def CongP : (k : Nat) → YP k → YP k → Prop
  | 0, a, b => Cong a b
  | k + 1, p, q => CongP k p.1 q.1 ∧ CongP k p.2 q.2

theorem cong_add {a b c d : Int} (h1 : Cong a b) (h2 : Cong c d) : Cong (a + c) (b + d) := by
  obtain ⟨t, ht⟩ := h1
  obtain ⟨u, hu⟩ := h2
  refine ⟨t + u, ?_⟩
  have e : a + c - (b + d) = (a - b) + (c - d) := by lib_int
  rw [e, ht, hu]; lib_int

theorem cong_mulL (v : Int) {a b : Int} (h : Cong a b) : Cong (v * a) (v * b) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨v * t, ?_⟩
  have e : v * a - v * b = v * (a - b) := by lib_int
  rw [e, ht]; lib_int

theorem ev_congP : ∀ (k : Nat) (p q : YP k) (x : List Bool), CongP k p q → Cong (evL k p x) (evL k q x)
  | 0, _, _, _, h => h
  | k + 1, _, _, [], h => cong_add (ev_congP k _ _ [] h.1) (ev_congP k _ _ [] h.2)
  | k + 1, _, _, b :: x, h => cong_add (ev_congP k _ _ x h.1) (cong_mulL (yv b) (ev_congP k _ _ x h.2))

/-- residues of the coefficients of the monomials of degree < d. -/
def cl : (k : Nat) → Nat → YP k → List Nat
  | 0, 0, _ => []
  | 0, _ + 1, c => [r3 c]
  | k + 1, d, p => cl k d p.1 ++ cl k (d - 1) p.2

def nm : Nat → Nat → Nat
  | 0, 0 => 0
  | 0, _ + 1 => 1
  | k + 1, d => nm k d + nm k (d - 1)

theorem lenN : ∀ (A B : List Nat), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [lenN A B, Nat.succ_add]

theorem len_cl : ∀ (k d : Nat) (p : YP k), (cl k d p).length = nm k d
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | k + 1, d, p => by
    show (cl k d p.1 ++ cl k (d - 1) p.2).length = nm k d + nm k (d - 1)
    rw [lenN, len_cl k d p.1, len_cl k (d - 1) p.2]

/-- read a polynomial back from a coefficient list; returns the rest of the list. -/
def mkR : (k : Nat) → Nat → List Nat → YP k × List Nat
  | 0, 0, l => ((0 : Int), l)
  | 0, _ + 1, [] => ((0 : Int), [])
  | 0, _ + 1, a :: l => (Int.ofNat a, l)
  | k + 1, d, l => (((mkR k d l).1, (mkR k (d - 1) (mkR k d l).2).1), (mkR k (d - 1) (mkR k d l).2).2)

theorem degZ_unpair (k : Nat) (p : YP (k + 1)) : ∀ d, DegZ (k + 1) d p → DegZ k d p.1 ∧ DegZ k (d - 1) p.2
  | 0, h => ⟨h.1, h.2⟩
  | 1, h => ⟨h.1, h.2⟩
  | _ + 2, h => ⟨h.1, h.2⟩

theorem appN_assoc : ∀ (A B C : List Nat), (A ++ B) ++ C = A ++ (B ++ C)
  | [], _, _ => rfl
  | a :: A, B, C => congrArg (List.cons a) (appN_assoc A B C)

/-- **Reading back a coefficient list.** -/
theorem mkR_cl : ∀ (k d : Nat) (p : YP k) (rest : List Nat), DegZ k d p →
    (mkR k d (cl k d p ++ rest)).2 = rest ∧ CongP k (mkR k d (cl k d p ++ rest)).1 p
  | 0, 0, p, rest, h => by
    refine ⟨rfl, ?_⟩
    show Cong 0 p
    have hp : p = (0 : Int) := h
    rw [hp]; exact cong_refl 0
  | 0, _ + 1, p, rest, _ => ⟨rfl, cong_symm (r3_dv p)⟩
  | k + 1, d, p, rest, h => by
    have hu := degZ_unpair k p d h
    show (mkR k (d - 1) (mkR k d ((cl k d p.1 ++ cl k (d - 1) p.2) ++ rest)).2).2 = rest ∧
      (CongP k (mkR k d ((cl k d p.1 ++ cl k (d - 1) p.2) ++ rest)).1 p.1 ∧
       CongP k (mkR k (d - 1) (mkR k d ((cl k d p.1 ++ cl k (d - 1) p.2) ++ rest)).2).1 p.2)
    rw [appN_assoc]
    have h1 := mkR_cl k d p.1 (cl k (d - 1) p.2 ++ rest) hu.1
    rw [h1.1]
    have h2 := mkR_cl k (d - 1) p.2 rest hu.2
    exact ⟨h2.1, h1.2, h2.2⟩

theorem memN_or : ∀ (A B : List Nat) (u : Nat), u ∈ A ++ B → u ∈ A ∨ u ∈ B
  | [], _, _, h => Or.inr h
  | _ :: _, _, _, List.Mem.head _ => Or.inl (List.Mem.head _)
  | _ :: A, B, u, List.Mem.tail _ h => match memN_or A B u h with
    | Or.inl h1 => Or.inl (List.Mem.tail _ h1)
    | Or.inr h2 => Or.inr h2

theorem mem_cl : ∀ (k d : Nat) (p : YP k) (a : Nat), a ∈ cl k d p → a < 3
  | 0, 0, _, _, h => nomatch h
  | 0, _ + 1, p, _, List.Mem.head _ => r3_lt p
  | k + 1, d, p, a, h => match memN_or _ _ a h with
    | Or.inl h1 => mem_cl k d p.1 a h1
    | Or.inr h2 => mem_cl k (d - 1) p.2 a h2

theorem mem_mapc (c : Nat) : ∀ (A : List (List Nat)) (v : List Nat), v ∈ A → c :: v ∈ A.map (fun w => c :: w)
  | _ :: _, _, List.Mem.head _ => List.Mem.head _
  | _ :: A, v, List.Mem.tail _ h => List.Mem.tail _ (mem_mapc c A v h)

theorem mem_appL : ∀ (A B : List (List Nat)) (v : List Nat), v ∈ A → v ∈ A ++ B
  | _ :: _, _, _, List.Mem.head _ => List.Mem.head _
  | _ :: A, B, v, List.Mem.tail _ h => List.Mem.tail _ (mem_appL A B v h)

theorem mem_appR : ∀ (A B : List (List Nat)) (v : List Nat), v ∈ B → v ∈ A ++ B
  | [], _, _, h => h
  | _ :: A, B, v, h => List.Mem.tail _ (mem_appR A B v h)

theorem memV : ∀ (l : List Nat), (∀ a, a ∈ l → a < 3) → l ∈ allV l.length
  | [], _ => List.Mem.head _
  | a :: l, h => by
    have ih := memV l (fun b hb => h b (List.Mem.tail _ hb))
    show a :: l ∈ (allV l.length).map (fun v => 0 :: v) ++
      ((allV l.length).map (fun v => 1 :: v) ++ (allV l.length).map (fun v => 2 :: v))
    have ha := h a (List.Mem.head _)
    match a, ha with
    | 0, _ => exact mem_appL _ _ _ (mem_mapc 0 _ _ ih)
    | 1, _ => exact mem_appR _ _ _ (mem_appL _ _ _ (mem_mapc 1 _ _ ih))
    | 2, _ => exact mem_appR _ _ _ (mem_appR _ _ _ (mem_mapc 2 _ _ ih))
    | n + 3, h3 => exact absurd h3 (Nat.not_lt_of_le (Nat.le_add_left 3 n))

/-- **Coefficient lists are residue vectors of the right length.** -/
theorem cl_mem (k d : Nat) (p : YP k) : cl k d p ∈ allV (nm k d) := by
  have h := memV (cl k d p) (mem_cl k d p)
  rw [len_cl] at h
  exact h

end LibAccYCoef

#print axioms LibAccYCoef.cong_add
#print axioms LibAccYCoef.cong_mulL
#print axioms LibAccYCoef.ev_congP
#print axioms LibAccYCoef.lenN
#print axioms LibAccYCoef.len_cl
#print axioms LibAccYCoef.degZ_unpair
#print axioms LibAccYCoef.appN_assoc
#print axioms LibAccYCoef.mkR_cl
#print axioms LibAccYCoef.memN_or
#print axioms LibAccYCoef.mem_cl
#print axioms LibAccYCoef.mem_mapc
#print axioms LibAccYCoef.mem_appL
#print axioms LibAccYCoef.mem_appR
#print axioms LibAccYCoef.memV
#print axioms LibAccYCoef.cl_mem
