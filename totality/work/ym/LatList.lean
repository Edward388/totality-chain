/-
  ym/LatList — T27, cycle 58 (general R×T certificates, step 3): vertex lists and index-membership predicates.
    upto n            [0, …, n − 1];  mem_upto
    verts n k         all coordinate lists of length k with entries < n;  mem_verts, verts_valid
    memB s l          Boolean membership of an index in a list
    memB_enc          for valid links, encL ℓ ∈ map encL L  ⇔  ℓ ∈ L   (by encL_inj)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.LatEnc

namespace LatList

open YMChain LatEnc S2cFinal AnimalSum

def upto : Nat → List Nat
  | 0 => []
  | n + 1 => upto n ++ [n]

theorem mem_upto : ∀ (n x : Nat), x + 1 ≤ n → memL x (upto n)
  | 0, _, h => nomatch h
  | n + 1, x, h => by
    rcases le_succ_cases (x + 1) n h with e | e
    · exact mem_append_r _ _ _ (Or.inl (Nat.succ.inj e))
    · exact mem_append_l _ _ _ (mem_upto n x e)

theorem upto_lt : ∀ (n x : Nat), memL x (upto n) → x + 1 ≤ n
  | 0, _, h => absurd h id
  | n + 1, x, h => by
    rcases mem_append_inv _ _ _ h with e | e
    · exact Nat.le_succ_of_le (upto_lt n x e)
    · rcases e with e | e
      · rw [e]; exact Nat.le_refl _
      · exact absurd e id

def verts (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => bindL (upto n) (fun x => (verts n k).map (fun v => x :: v))

theorem mem_verts (n : Nat) : ∀ (k : Nat) (v : List Nat), v.length = k → allLt n v → memL v (verts n k)
  | 0, [], _, _ => Or.inl rfl
  | k + 1, x :: v, hl, hv =>
    mem_bindL _ (x :: v) x (mem_map (fun v => x :: v) v _ (mem_verts n k v (Nat.succ.inj hl) hv.2)) _ (mem_upto n x hv.1)

theorem mem_bindL_inv {A B : Type} (f : A → List B) (y : B) : ∀ l : List A, memL y (bindL l f) → ∃ a, memL a l ∧ memL y (f a)
  | [], h => absurd h id
  | x :: l, h => by
    rcases mem_append_inv _ _ _ h with e | e
    · exact ⟨x, Or.inl rfl, e⟩
    · obtain ⟨a, ha, hy⟩ := mem_bindL_inv f y l e
      exact ⟨a, Or.inr ha, hy⟩

theorem verts_valid (n : Nat) : ∀ (k : Nat) (v : List Nat), memL v (verts n k) → v.length = k ∧ allLt n v
  | 0, v, h => by
    rcases h with e | e
    · rw [e]; exact ⟨rfl, trivial⟩
    · exact absurd e id
  | k + 1, v, h => by
    obtain ⟨x, hx, hv⟩ := mem_bindL_inv _ v _ h
    obtain ⟨w, hw, ew⟩ := mem_map_inv _ v _ hv
    rw [← ew]
    have r := verts_valid n k w hw
    exact ⟨congrArg Nat.succ r.1, ⟨upto_lt n x hx, r.2⟩⟩

def memB (s : Nat) : List Nat → Bool
  | [] => false
  | x :: l => (x == s) || memB s l

theorem memB_of {A : Type} (e : A → Nat) (a : A) : ∀ l : List A, memL a l → memB (e a) (l.map e) = true
  | [], h => absurd h id
  | x :: l, h => by
    show ((e x == e a) || memB (e a) (l.map e)) = true
    rcases h with h | h
    · rw [h, SparseDot.beq_self]; rfl
    · rw [memB_of e a l h]; cases (e x == e a) <;> rfl

theorem memB_inv {A : Type} (e : A → Nat) (s : Nat) : ∀ l : List A, memB s (l.map e) = true → ∃ a, memL a l ∧ e a = s
  | [], h => absurd h (fun c => Bool.noConfusion c)
  | x :: l, h => by
    have h' : ((e x == s) || memB s (l.map e)) = true := h
    cases hx : (e x == s)
    · rw [hx] at h'
      obtain ⟨a, ha, ea⟩ := memB_inv e s l h'
      exact ⟨a, Or.inr ha, ea⟩
    · exact ⟨x, Or.inl rfl, Box3Area.beq_nat _ _ hx⟩

/-- A valid link of a box, as a pair (vertex, direction). -/
def validL (n d k : Nat) (l : List Nat × Nat) : Prop := l.1.length = k ∧ allLt n l.1 ∧ l.2 + 1 ≤ d

/-- **For valid links: the index of ℓ is in the index list of L iff ℓ ∈ L.** -/
theorem memB_enc (n d k : Nat) (ℓ : List Nat × Nat) (hℓ : validL n d k ℓ) (L : List (List Nat × Nat))
    (hL : ∀ m, memL m L → validL n d k m) :
    memB (encL n d ℓ.1 ℓ.2) (L.map (fun m => encL n d m.1 m.2)) = true → memL ℓ L := by
  intro h
  obtain ⟨m, hm, em⟩ := memB_inv (fun m => encL n d m.1 m.2) _ L h
  have vm := hL m hm
  obtain ⟨e1, e2⟩ := encL_inj n d m.1 ℓ.1 m.2 ℓ.2 (vm.1.trans hℓ.1.symm) vm.2.1 hℓ.2.1 vm.2.2 hℓ.2.2 em
  have : m = ℓ := by
    cases m with
    | mk a b =>
      cases ℓ with
      | mk c e =>
        have e1' : a = c := e1
        have e2' : b = e := e2
        rw [e1', e2']
  rw [← this]; exact hm

end LatList

#print axioms LatList.upto
#print axioms LatList.mem_upto
#print axioms LatList.upto_lt
#print axioms LatList.verts
#print axioms LatList.mem_verts
#print axioms LatList.mem_bindL_inv
#print axioms LatList.verts_valid
#print axioms LatList.memB
#print axioms LatList.memB_of
#print axioms LatList.memB_inv
#print axioms LatList.validL
#print axioms LatList.memB_enc
