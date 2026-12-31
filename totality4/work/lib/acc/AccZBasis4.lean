/-
  lib/acc/AccZBasis4.lean — T46 shared library, P vs NP cell 5' (round 1625, piece (c2) of mod3_lower2): term-list
  polynomials over F_4 in 0/1 variables and the basis behind Smolensky's argument for MOD_3 in characteristic 2. A
  term (c, m) is a coefficient c in F_4 and a monomial m (0/1 vector); tv4 x T is the sum of c over the terms whose
  monomial lies below x. For c in F_4 and a subset U, zP c U is the term list of prod_{i in U} (1 + c x_i); its value
  is zv c U x (tv_zP), its monomials have the length of U (zP_len) and at most |U| ones (zP_deg). With c = w^2 the
  value is w^{|U cap x|}; with c = w it is w^{2|U cap x|}. Since w * w^2 = 1, every basis element is the full
  product w^{|x|} times the complementary element for c = w (zv_flip): a high-degree basis element becomes
  w^{|x|} times a low-degree one.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPigeon4
import lib.acc.AccYBasis3

namespace LibAccZBasis4
open LibAccF4 LibAccAnfGates LibAccAnfDeg3 LibAccYBasis3

abbrev Tm4 := F4 × List Bool

def tv4 (x : List Bool) : List Tm4 → F4
  | [] => .z
  | t :: T => add (mul t.1 (bf (leL t.2 x))) (tv4 x T)

/-- prepend the bit h to every monomial. -/
def pre (h : Bool) : List Tm4 → List Tm4
  | [] => []
  | t :: T => (t.1, h :: t.2) :: pre h T

/-- multiply every coefficient by c. -/
def scT (c : F4) : List Tm4 → List Tm4
  | [] => []
  | t :: T => (mul c t.1, t.2) :: scT c T

theorem tv4_app (x : List Bool) : ∀ A B : List Tm4, tv4 x (A ++ B) = add (tv4 x A) (tv4 x B)
  | [], B => rfl
  | t :: A, B => by
    show add _ (tv4 x (A ++ B)) = add (add _ (tv4 x A)) (tv4 x B)
    rw [tv4_app x A B, add_assoc]

theorem tv4_pre_f (b : Bool) (x : List Bool) : ∀ T : List Tm4, tv4 (b :: x) (pre false T) = tv4 x T
  | [] => rfl
  | t :: T => by
    show add (mul t.1 (bf (leL (false :: t.2) (b :: x)))) (tv4 (b :: x) (pre false T)) =
      add (mul t.1 (bf (leL t.2 x))) (tv4 x T)
    rw [tv4_pre_f b x T]
    have e : leL (false :: t.2) (b :: x) = leL t.2 x := by cases b <;> rfl
    rw [e]

theorem tv4_pre_t (b : Bool) (x : List Bool) : ∀ T : List Tm4, tv4 (b :: x) (pre true T) = mul (bf b) (tv4 x T)
  | [] => by cases b <;> rfl
  | t :: T => by
    show add (mul t.1 (bf (leL (true :: t.2) (b :: x)))) (tv4 (b :: x) (pre true T)) =
      mul (bf b) (add (mul t.1 (bf (leL t.2 x))) (tv4 x T))
    rw [tv4_pre_t b x T]
    have e : leL (true :: t.2) (b :: x) = (b && leL t.2 x) := by cases b <;> rfl
    rw [e]
    generalize t.1 = c
    generalize leL t.2 x = l
    generalize tv4 x T = v
    cases b <;> cases l <;> cases c <;> cases v <;> rfl

theorem tv4_sc (c : F4) (x : List Bool) : ∀ T : List Tm4, tv4 x (scT c T) = mul c (tv4 x T)
  | [] => (mul_z c).symm
  | t :: T => by
    show add (mul (mul c t.1) (bf (leL t.2 x))) (tv4 x (scT c T)) = mul c (add (mul t.1 (bf (leL t.2 x))) (tv4 x T))
    rw [tv4_sc c x T, mul_add, mul_assoc]

theorem mem_pre_inv (h : Bool) (t : Tm4) : ∀ T : List Tm4, t ∈ pre h T → Exists fun u => u ∈ T ∧ t.2 = h :: u.2
  | [], hm => absurd hm List.not_mem_nil
  | u :: T, hm => by
    cases hm with
    | head => exact ⟨u, List.Mem.head T, rfl⟩
    | tail _ hm' =>
      obtain ⟨v, hv, e⟩ := mem_pre_inv h t T hm'
      exact ⟨v, List.Mem.tail u hv, e⟩

theorem mem_sc_inv (c : F4) (t : Tm4) : ∀ T : List Tm4, t ∈ scT c T → Exists fun u => u ∈ T ∧ t.2 = u.2
  | [], hm => absurd hm List.not_mem_nil
  | u :: T, hm => by
    cases hm with
    | head => exact ⟨u, List.Mem.head T, rfl⟩
    | tail _ hm' =>
      obtain ⟨v, hv, e⟩ := mem_sc_inv c t T hm'
      exact ⟨v, List.Mem.tail u hv, e⟩

theorem mem4_app_inv (t : Tm4) : ∀ A B : List Tm4, t ∈ A ++ B → t ∈ A ∨ t ∈ B
  | [], _, hm => Or.inr hm
  | a :: A, B, hm => by
    cases hm with
    | head => exact Or.inl (List.Mem.head A)
    | tail _ hm' =>
      cases mem4_app_inv t A B hm' with
      | inl h => exact Or.inl (List.Mem.tail a h)
      | inr h => exact Or.inr h

/-- the term list of prod_{i in U} (1 + c x_i). -/
def zP (c : F4) : List Bool → List Tm4
  | [] => [(.o, [])]
  | false :: U => pre false (zP c U)
  | true :: U => pre false (zP c U) ++ scT c (pre true (zP c U))

/-- its value. -/
def zv (c : F4) : List Bool → List Bool → F4
  | [], _ => .o
  | _ :: _, [] => .o
  | false :: U, _ :: x => zv c U x
  | true :: U, b :: x => mul (add .o (mul c (bf b))) (zv c U x)

theorem tv_zP (c : F4) : ∀ (U x : List Bool), U.length = x.length → tv4 x (zP c U) = zv c U x
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | false :: U, b :: x, h => by
    show tv4 (b :: x) (pre false (zP c U)) = zv c U x
    rw [tv4_pre_f, tv_zP c U x (Nat.succ.inj h)]
  | true :: U, b :: x, h => by
    show tv4 (b :: x) (pre false (zP c U) ++ scT c (pre true (zP c U))) = mul (add .o (mul c (bf b))) (zv c U x)
    rw [tv4_app, tv4_sc, tv4_pre_f, tv4_pre_t, tv_zP c U x (Nat.succ.inj h)]
    generalize zv c U x = v
    cases b <;> cases c <;> cases v <;> rfl

theorem zP_len (c : F4) : ∀ (U : List Bool) (s : Tm4), s ∈ zP c U → s.2.length = U.length
  | [], s, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact absurd h' List.not_mem_nil
  | false :: U, s, h => by
    obtain ⟨u, hu, e⟩ := mem_pre_inv false s _ h
    rw [e]; exact congrArg Nat.succ (zP_len c U u hu)
  | true :: U, s, h => by
    cases mem4_app_inv s _ _ h with
    | inl h1 => obtain ⟨u, hu, e⟩ := mem_pre_inv false s _ h1; rw [e]; exact congrArg Nat.succ (zP_len c U u hu)
    | inr h1 =>
      obtain ⟨v, hv, e1⟩ := mem_sc_inv c s _ h1
      obtain ⟨u, hu, e⟩ := mem_pre_inv true v _ hv
      rw [e1, e]; exact congrArg Nat.succ (zP_len c U u hu)

theorem zP_deg (c : F4) : ∀ (U : List Bool) (s : Tm4), s ∈ zP c U → ones s.2 ≤ ones U
  | [], s, h => by
    cases h with
    | head => exact Nat.le_refl 0
    | tail _ h' => exact absurd h' List.not_mem_nil
  | false :: U, s, h => by
    obtain ⟨u, hu, e⟩ := mem_pre_inv false s _ h
    rw [e]; exact zP_deg c U u hu
  | true :: U, s, h => by
    cases mem4_app_inv s _ _ h with
    | inl h1 =>
      obtain ⟨u, hu, e⟩ := mem_pre_inv false s _ h1
      rw [e]; exact Nat.le_succ_of_le (zP_deg c U u hu)
    | inr h1 =>
      obtain ⟨v, hv, e1⟩ := mem_sc_inv c s _ h1
      obtain ⟨u, hu, e⟩ := mem_pre_inv true v _ hv
      rw [e1, e]; exact Nat.succ_le_succ (zP_deg c U u hu)

/-- **flip: w^{|U cap x|} = w^{|x|} * w^{2|x minus U|}.** -/
theorem zv_flip : ∀ (U x : List Bool), U.length = x.length →
    zv .w2 U x = mul (zv .w2 (full x.length) x) (zv .w (comp U) x)
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | false :: U, b :: x, h => by
    show zv .w2 U x = mul (mul (add .o (mul .w2 (bf b))) (zv .w2 (full x.length) x))
      (mul (add .o (mul .w (bf b))) (zv .w (comp U) x))
    rw [zv_flip U x (Nat.succ.inj h)]
    generalize zv .w2 (full x.length) x = F
    generalize zv .w (comp U) x = Z
    cases b <;> cases F <;> cases Z <;> rfl
  | true :: U, b :: x, h => by
    show mul (add .o (mul .w2 (bf b))) (zv .w2 U x) = mul (mul (add .o (mul .w2 (bf b))) (zv .w2 (full x.length) x))
      (zv .w (comp U) x)
    rw [zv_flip U x (Nat.succ.inj h)]
    generalize zv .w2 (full x.length) x = F
    generalize zv .w (comp U) x = Z
    cases b <;> cases F <;> cases Z <;> rfl

end LibAccZBasis4

#print axioms LibAccZBasis4.tv4_app
#print axioms LibAccZBasis4.tv4_pre_f
#print axioms LibAccZBasis4.tv4_pre_t
#print axioms LibAccZBasis4.tv4_sc
#print axioms LibAccZBasis4.mem_pre_inv
#print axioms LibAccZBasis4.mem_sc_inv
#print axioms LibAccZBasis4.mem4_app_inv
#print axioms LibAccZBasis4.tv_zP
#print axioms LibAccZBasis4.zP_len
#print axioms LibAccZBasis4.zP_deg
#print axioms LibAccZBasis4.zv_flip
