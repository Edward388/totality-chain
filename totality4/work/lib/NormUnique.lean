/-
  lib/NormUnique.lean — T46 shared library (G2425–G2426, for agent1 T48 (OPEN: bijectivity of the normalized product map)):
  uniqueness of factorization into normalized atoms, as a plain permutation (no signs), in O = ℤ[θ].
    Pm            permutation of lists (cons, swap, trans)
    SP            elementwise association (a = b ∨ a = −b)
    ap_split      AP L L′ ⇒ ∃ M, Pm L M ∧ SP M L′        (an associate permutation is a permutation followed by signs)
    sp_eq         SP M L′ with both sides normalized ⇒ M = L′
    to_atomS      a list of AtomN is elementwise associate to a list of AtomS (product changes by ±)
    unique_norm   two lists of normalized atoms with the same product are permutations of each other
    prodL_app     prodL (L ++ L′) = prodL L · prodL L′
    bij163        d = 163: the normalized product map from lists of normalized atoms (up to Pm) onto normalized β with
                  163 ∤ N β is onto, injective up to Pm, and multiplicative
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormFactor
import lib.UniqueO

namespace LibNormUnique
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibFactorO LibFactorStrict
  LibInertPow LibUniqueO LibNormFactor

inductive Pm : List (Int × Int) → List (Int × Int) → Prop
  | nil : Pm [] []
  | cons (a : Int × Int) {L M : List (Int × Int)} : Pm L M → Pm (a :: L) (a :: M)
  | swap (a b : Int × Int) (L : List (Int × Int)) : Pm (a :: b :: L) (b :: a :: L)
  | trans {L1 L2 L3 : List (Int × Int)} : Pm L1 L2 → Pm L2 L3 → Pm L1 L3

inductive SP : List (Int × Int) → List (Int × Int) → Prop
  | nil : SP [] []
  | cons {a b : Int × Int} {L M : List (Int × Int)} : (a = b ∨ a = neg b) → SP L M → SP (a :: L) (b :: M)

theorem rel_symm {a b : Int × Int} (h : a = b ∨ a = neg b) : b = a ∨ b = neg a := by
  cases h with
  | inl e => exact Or.inl e.symm
  | inr e => exact Or.inr (by rw [e, neg_neg'])

theorem rel_trans {a b c : Int × Int} (h1 : a = b ∨ a = neg b) (h2 : b = c ∨ b = neg c) : a = c ∨ a = neg c := by
  cases h1 with
  | inl e1 => rw [e1]; exact h2
  | inr e1 =>
    cases h2 with
    | inl e2 => rw [e1, e2]; exact Or.inr rfl
    | inr e2 => rw [e1, e2, neg_neg']; exact Or.inl rfl

theorem sp_refl : ∀ L : List (Int × Int), SP L L
  | [] => SP.nil
  | _ :: L => SP.cons (Or.inl rfl) (sp_refl L)

theorem sp_symm : ∀ {L M : List (Int × Int)}, SP L M → SP M L
  | _, _, SP.nil => SP.nil
  | _, _, SP.cons r h => SP.cons (rel_symm r) (sp_symm h)

theorem sp_trans : ∀ {A B C : List (Int × Int)}, SP A B → SP B C → SP A C
  | _, _, _, SP.nil, SP.nil => SP.nil
  | _, _, _, SP.cons r1 h1, SP.cons r2 h2 => SP.cons (rel_trans r1 r2) (sp_trans h1 h2)

theorem sp_ap : ∀ {L M : List (Int × Int)}, SP L M → AP L M
  | _, _, SP.nil => AP.nil
  | _, _, SP.cons r h => AP.cons r (sp_ap h)

theorem pm_mem : ∀ {L M : List (Int × Int)}, Pm L M → ∀ x, x ∈ M → x ∈ L
  | _, _, Pm.nil, _, h => h
  | _, _, Pm.cons a p, x, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail a (pm_mem p x h')
  | _, _, Pm.swap a b L, x, h => by
    cases h with
    | head => exact List.Mem.tail a (List.Mem.head L)
    | tail _ h' =>
      cases h' with
      | head => exact List.Mem.head _
      | tail _ h'' => exact List.Mem.tail a (List.Mem.tail b h'')
  | _, _, Pm.trans p1 p2, x, h => pm_mem p1 x (pm_mem p2 x h)

/-- signs can be moved past a permutation. -/
theorem commute : ∀ {L2 M2 : List (Int × Int)}, Pm L2 M2 → ∀ M1 : List (Int × Int), SP M1 L2 →
    ∃ M' : List (Int × Int), Pm M1 M' ∧ SP M' M2
  | _, _, Pm.nil, _, s => ⟨[], by cases s; exact Pm.nil, SP.nil⟩
  | _, _, Pm.cons a p, _, s => by
    cases s with
    | @cons b _ R _ r s' =>
      obtain ⟨M', p', s''⟩ := commute p R s'
      exact ⟨b :: M', Pm.cons b p', SP.cons r s''⟩
  | _, _, Pm.swap a b L, _, s => by
    cases s with
    | @cons x _ R _ rx s' =>
      cases s' with
      | @cons y _ R' _ ry s'' =>
        exact ⟨y :: x :: R', Pm.swap x y R', SP.cons ry (SP.cons rx s'')⟩
  | _, _, Pm.trans p1 p2, M1, s => by
    obtain ⟨A, pA, sA⟩ := commute p1 M1 s
    obtain ⟨B, pB, sB⟩ := commute p2 A sA
    exact ⟨B, Pm.trans pA pB, sB⟩

/-- **An associate permutation is a permutation followed by signs.** -/
theorem ap_split : ∀ {L L' : List (Int × Int)}, AP L L' → ∃ M : List (Int × Int), Pm L M ∧ SP M L'
  | _, _, AP.nil => ⟨[], Pm.nil, SP.nil⟩
  | _, _, @AP.cons a _ _ _ r h => by
    obtain ⟨M, p, s⟩ := ap_split h
    exact ⟨a :: M, Pm.cons a p, SP.cons r s⟩
  | _, _, AP.swap a b L => ⟨b :: a :: L, Pm.swap a b L, sp_refl _⟩
  | _, _, AP.trans h1 h2 => by
    obtain ⟨M1, p1, s1⟩ := ap_split h1
    obtain ⟨M2, p2, s2⟩ := ap_split h2
    obtain ⟨M', p', s'⟩ := commute p2 M1 s1
    exact ⟨M', Pm.trans p1 p', sp_trans s' s2⟩

/-- **Signs between normalized lists are trivial.** -/
theorem sp_eq (P : Int × Int → Prop) (hsign : ∀ x, P x → P (neg x) → False) :
    ∀ {M L : List (Int × Int)}, SP M L → (∀ x, x ∈ M → P x) → (∀ x, x ∈ L → P x) → M = L
  | _, _, SP.nil, _, _ => rfl
  | _, _, @SP.cons a b R S r s, hM, hL => by
    have e1 : a = b := by
      cases r with
      | inl e => exact e
      | inr e =>
        exfalso
        have ha := hM a (List.Mem.head R)
        rw [e] at ha
        exact hsign b (hL b (List.Mem.head S)) ha
    have e2 : R = S := sp_eq P hsign s (fun x hx => hM x (List.Mem.tail a hx)) (fun x hx => hL x (List.Mem.tail b hx))
    rw [e1, e2]

/-- a list of AtomN is elementwise associate to a list of AtomS. -/
theorem to_atomS (K : Int) : ∀ L : List (Int × Int), (∀ g, g ∈ L → AtomN K g) →
    ∃ M : List (Int × Int), (∀ g, g ∈ M → AtomS K g) ∧ SP L M ∧ (prodL K M = prodL K L ∨ prodL K M = neg (prodL K L))
  | [], _ => ⟨[], (fun g hg => by cases hg), SP.nil, Or.inl rfl⟩
  | a :: L, h => by
    obtain ⟨M, hM, sM, eM⟩ := to_atomS K L (fun g hg => h g (List.Mem.tail a hg))
    cases h a (List.Mem.head L) with
    | inl ha =>
      refine ⟨a :: M, fun g hg => ?_, SP.cons (Or.inl rfl) sM, ?_⟩
      · cases hg with
        | head => exact ha
        | tail _ h' => exact hM g h'
      · show mul K a (prodL K M) = mul K a (prodL K L) ∨ mul K a (prodL K M) = neg (mul K a (prodL K L))
        cases eM with
        | inl e => rw [e]; exact Or.inl rfl
        | inr e => rw [e, mul_neg]; exact Or.inr rfl
    | inr ha =>
      refine ⟨neg a :: M, fun g hg => ?_, SP.cons (Or.inr (neg_neg' a).symm) sM, ?_⟩
      · cases hg with
        | head => exact ha
        | tail _ h' => exact hM g h'
      · show mul K (neg a) (prodL K M) = mul K a (prodL K L) ∨ mul K (neg a) (prodL K M) = neg (mul K a (prodL K L))
        cases eM with
        | inl e => rw [e, mul_neg_left]; exact Or.inr rfl
        | inr e => rw [e, mul_neg_left, mul_neg, neg_neg']; exact Or.inl rfl

theorem sign_comb {a b c : Int × Int} (ha : a = c ∨ a = neg c) (hb : b = c ∨ b = neg c) : a = b ∨ a = neg b :=
  rel_trans ha (rel_symm hb)

/-- **Unique factorization into normalized atoms (plain permutation).** -/
theorem unique_norm (k : Nat) (P : Int × Int → Prop) (hsign : ∀ x, P x → P (neg x) → False)
    (L L' : List (Int × Int)) (hL : ∀ g, g ∈ L → AtomN ((k + 2 : Nat) : Int) g ∧ P g)
    (hL' : ∀ g, g ∈ L' → AtomN ((k + 2 : Nat) : Int) g ∧ P g)
    (h : prodL ((k + 2 : Nat) : Int) L = prodL ((k + 2 : Nat) : Int) L') : Pm L L' := by
  obtain ⟨M, hM, sM, eM⟩ := to_atomS _ L (fun g hg => (hL g hg).1)
  obtain ⟨M', hM', sM', eM'⟩ := to_atomS _ L' (fun g hg => (hL' g hg).1)
  rw [← h] at eM'
  have hap : AP M M' := unique k M' M hM hM' (sign_comb eM eM')
  have hall : AP L L' := AP.trans (sp_ap sM) (AP.trans hap (sp_ap (sp_symm sM')))
  obtain ⟨N0, pN, sN⟩ := ap_split hall
  have eN : N0 = L' := sp_eq P hsign sN (fun x hx => (hL x (pm_mem pN x hx)).2) (fun x hx => (hL' x hx).2)
  rw [← eN]; exact pN

theorem prodL_app (K : Int) : ∀ L L' : List (Int × Int), prodL K (L ++ L') = mul K (prodL K L) (prodL K L')
  | [], L' => (mul_comm K _ _).trans (mul_one K _) |>.symm |> fun e => by
      show prodL K L' = mul K (1, 0) (prodL K L'); exact e
  | a :: L, L' => by
    show mul K a (prodL K (L ++ L')) = mul K (mul K a (prodL K L)) (prodL K L')
    rw [prodL_app K L L', mul_assoc]

/-- **d = 163: the normalized product map.** Onto normalized β with 163 ∤ N β, injective up to permutation,
  and multiplicative (products of normalized-atom lists are normalized, concatenation ↦ product). -/
theorem bij163 :
    (∀ (n : Nat) (β : Int × Int), Nm 41 β = ((n + 1 : Nat) : Int) → ¬ IDv ((162 + 1 : Nat) : Int) ((n + 1 : Nat) : Int) →
      Nrm (162 + 1) 41 β → ∃ L : List (Int × Int), (∀ g, g ∈ L → AtomN 41 g ∧ Nrm (162 + 1) 41 g) ∧ β = prodL 41 L) ∧
    (∀ L L' : List (Int × Int), (∀ g, g ∈ L → AtomN 41 g ∧ Nrm (162 + 1) 41 g) →
      (∀ g, g ∈ L' → AtomN 41 g ∧ Nrm (162 + 1) 41 g) → prodL 41 L = prodL 41 L' → Pm L L') ∧
    (∀ L : List (Int × Int), (∀ g, g ∈ L → Nrm (162 + 1) 41 g) → Nrm (162 + 1) 41 (prodL 41 L)) ∧
    (∀ L L' : List (Int × Int), prodL 41 (L ++ L') = mul 41 (prodL 41 L) (prodL 41 L')) := by
  have hK : 4 * (41 : Int) - 1 = ((162 + 1 : Nat) : Int) := rfl
  refine ⟨fun n β h hd hN => ?_, fun L L' hL hL' e => ?_, fun L hL => ?_, prodL_app 41⟩
  · obtain ⟨L, hL, _, hplus⟩ := nf163 n β h hd
    exact ⟨L, hL, hplus hN⟩
  · exact unique_norm 39 (Nrm (162 + 1) 41) (fun x hx hx' => nrm_sign 162 (by decide) p163 n163 pm163 41 x hx hx')
      L L' hL hL' e
  · exact nrm_prod (by decide) (prime_of_table (by decide) p163) 41 hK L hL

end LibNormUnique

#print axioms LibNormUnique.sp_trans
#print axioms LibNormUnique.pm_mem
#print axioms LibNormUnique.commute
#print axioms LibNormUnique.ap_split
#print axioms LibNormUnique.sp_eq
#print axioms LibNormUnique.to_atomS
#print axioms LibNormUnique.unique_norm
#print axioms LibNormUnique.prodL_app
#print axioms LibNormUnique.bij163

#print axioms LibNormUnique.rel_symm
#print axioms LibNormUnique.rel_trans
#print axioms LibNormUnique.sp_refl
#print axioms LibNormUnique.sp_symm
#print axioms LibNormUnique.sp_ap
#print axioms LibNormUnique.sign_comb
