/-
  lib/acc/AccFinFermat.lean — T46 shared library (general tool; window-5 request TLA9f, step 3): Fermat's little
  theorem in any finite commutative ring without zero divisors, from a complete duplicate-free list of its elements.
  With U the nonzero elements, every x in U satisfies x^|U| = 1 (fin_fermat). Proof: multiplication by x maps U into U
  without repetition, so the product of U is unchanged (lprod_eq, a product over two duplicate-free lists with the same
  members and the same length), while it also equals x^|U| times the product of U, which is nonzero.
    lprod, lmap, lprod_erase, lprod_eq, lprod_map, lprod_ne, dist_map, fin_fermat
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KumUnits
import lib.FermatRing

namespace LibAccFinFermat
open DetChain LibRing LibKumUnits

variable {R : Type} (K : CRing R)

/-- the product of a list. -/
def lprod : List R → R
  | [] => K.one
  | a :: l => K.mul a (lprod l)

/-- multiplication of every entry by x. -/
def lmap (x : R) : List R → List R
  | [] => []
  | a :: l => K.mul x a :: lmap x l

theorem lprod_erase (d : DecidableEq R) (a : R) : ∀ {M : List R}, LibPoly.Dist M → a ∈ M →
    lprod K M = K.mul a (lprod K (erase d a M))
  | [], _, h => absurd h List.not_mem_nil
  | b :: M, hD, h => by
    show K.mul b (lprod K M) = K.mul a (lprod K (cond (@decide (b = a) (d b a)) (erase d a M) (b :: erase d a M)))
    cases e : @decide (b = a) (d b a) with
    | true =>
      have hb : b = a := dec_t d e
      show K.mul b (lprod K M) = K.mul a (lprod K (erase d a M))
      have hn : a ∈ M → False := fun hm => hD.1 a hm hb.symm
      rw [erase_absent d a hn, hb]
    | false =>
      have hb : b ≠ a := dec_f d e
      have hm : a ∈ M := by
        cases h with
        | head => exact absurd rfl hb
        | tail _ h' => exact h'
      show K.mul b (lprod K M) = K.mul a (K.mul b (lprod K (erase d a M)))
      rw [lprod_erase d a hD.2 hm]
      generalize lprod K (erase d a M) = P
      lib_ring

theorem len_nil {T : Type} : ∀ {M : List T}, len M = 0 → M = []
  | [], _ => rfl
  | _ :: _, h => Nat.noConfusion h

/-- **Same members, same length, no repetition ⇒ same product.** -/
theorem lprod_eq (d : DecidableEq R) : ∀ {L M : List R}, LibPoly.Dist L → LibPoly.Dist M → len L = len M →
    (∀ a, a ∈ L → a ∈ M) → lprod K L = lprod K M
  | [], M, _, _, hl, _ => by rw [len_nil hl.symm]
  | a :: L, M, hL, hM, hl, hs => by
    have ha : a ∈ M := hs a (List.Mem.head L)
    rw [lprod_erase K d a hM ha]
    show K.mul a (lprod K L) = K.mul a (lprod K (erase d a M))
    have hle : len L = len (erase d a M) := by
      have h1 := len_erase d a ha hM
      have h2 : len L + 1 = len M := hl
      exact Nat.succ.inj (h2.trans h1.symm)
    have hs' : ∀ b, b ∈ L → b ∈ erase d a M := fun b hb =>
      mem_erase d a (hL.1 b hb) (hs b (List.Mem.tail a hb))
    rw [lprod_eq d hL.2 (dist_erase d a hM) hle hs']

theorem lprod_map (x : R) : ∀ U : List R, lprod K (lmap K x U) = K.mul (pw K x (len U)) (lprod K U)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | a :: U => by
    show K.mul (K.mul x a) (lprod K (lmap K x U)) = K.mul (K.mul (pw K x (len U)) x) (K.mul a (lprod K U))
    rw [lprod_map x U]
    generalize pw K x (len U) = w
    generalize lprod K U = P
    lib_ring

theorem len_map (x : R) : ∀ U : List R, len (lmap K x U) = len U
  | [] => rfl
  | _ :: U => congrArg (· + 1) (len_map x U)

theorem mem_map_inv (x : R) {y : R} : ∀ {U : List R}, y ∈ lmap K x U → ∃ u, u ∈ U ∧ y = K.mul x u
  | [], h => absurd h List.not_mem_nil
  | a :: U, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head U, rfl⟩
    | tail _ h' =>
      obtain ⟨u, hu, e⟩ := mem_map_inv x h'
      exact ⟨u, List.Mem.tail a hu, e⟩

theorem dist_map (hK : NoZD K) (x : R) (hx : x ≠ K.zero) : ∀ {U : List R}, LibPoly.Dist U → LibPoly.Dist (lmap K x U)
  | [], _ => trivial
  | a :: U, hD => by
    refine ⟨fun b hb e => ?_, dist_map hK x hx hD.2⟩
    obtain ⟨u, hu, eu⟩ := mem_map_inv K x hb
    have : u = a := inj1' K hK x u a hx (eu.symm.trans e)
    exact hD.1 u hu this

theorem lprod_ne (hK : NoZD K) (h10 : K.one ≠ K.zero) : ∀ {U : List R}, (∀ u, u ∈ U → u ≠ K.zero) → lprod K U ≠ K.zero
  | [], _ => h10
  | a :: U, h => fun e => by
    cases hK a (lprod K U) e with
    | inl h' => exact h a (List.Mem.head U) h'
    | inr h' => exact lprod_ne hK h10 (fun u hu => h u (List.Mem.tail a hu)) h'

theorem len_eq {T : Type} : ∀ l : List T, len l = l.length
  | [] => rfl
  | _ :: l => by show len l + 1 = l.length + 1; rw [len_eq l]

theorem ne_of_mem_erase (d : DecidableEq R) (z : R) {x : R} : ∀ {l : List R}, x ∈ erase d z l → x ≠ z
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    have h' : x ∈ cond (@decide (a = z) (d a z)) (erase d z l) (a :: erase d z l) := h
    cases e : @decide (a = z) (d a z) with
    | true => rw [e] at h'; exact ne_of_mem_erase d z h'
    | false =>
      rw [e] at h'
      cases h' with
      | head => exact dec_f d e
      | tail _ h'' => exact ne_of_mem_erase d z h''

/-- **Fermat in a finite ring without zero divisors**: every nonzero x satisfies x^|U| = 1. -/
theorem fin_fermat (d : DecidableEq R) (els : List R) (comp : ∀ a, a ∈ els) (dist : LibPoly.Dist els) (hK : NoZD K)
    (h10 : K.one ≠ K.zero) : ∀ x, x ∈ erase d K.zero els → pw K x (erase d K.zero els).length = K.one := by
  intro x hx
  have hx0 : x ≠ K.zero := ne_of_mem_erase d K.zero hx
  have hDU : LibPoly.Dist (erase d K.zero els) := dist_erase d K.zero dist
  have hnz : ∀ u, u ∈ erase d K.zero els → u ≠ K.zero := fun u hu => ne_of_mem_erase d K.zero hu
  have hmem : ∀ y, y ∈ lmap K x (erase d K.zero els) → y ∈ erase d K.zero els := fun y hy => by
    obtain ⟨u, hu, e⟩ := mem_map_inv K x hy
    have hy0 : y ≠ K.zero := fun h0 => by
      cases hK x u (e.symm.trans h0) with
      | inl h' => exact hx0 h'
      | inr h' => exact hnz u hu h'
    exact mem_erase d K.zero hy0 (comp y)
  have hP := lprod_eq K d (dist_map K hK x hx0 hDU) hDU (len_map K x _) hmem
  rw [lprod_map] at hP
  have hP1 : K.mul (pw K x (len (erase d K.zero els))) (lprod K (erase d K.zero els)) =
      K.mul K.one (lprod K (erase d K.zero els)) := by
    rw [hP]; generalize lprod K (erase d K.zero els) = P; lib_ring
  have h := LibFermatRing.cancel_r K hK _ _ _ (lprod_ne K hK h10 hnz) hP1
  rw [← len_eq]; exact h

end LibAccFinFermat

#print axioms LibAccFinFermat.fin_fermat
#print axioms LibAccFinFermat.lprod_erase
#print axioms LibAccFinFermat.len_nil
#print axioms LibAccFinFermat.lprod_eq
#print axioms LibAccFinFermat.lprod_map
#print axioms LibAccFinFermat.len_map
#print axioms LibAccFinFermat.mem_map_inv
#print axioms LibAccFinFermat.dist_map
#print axioms LibAccFinFermat.lprod_ne
#print axioms LibAccFinFermat.len_eq
#print axioms LibAccFinFermat.ne_of_mem_erase
