/-
  lang/SCBEig — SC_MAP step S11-B5d (the separation data of lang/SCBAsm.lefB_of_strings for X = Lambda L). Over a
  commutative ring in which every positive integer is invertible (InvNat; the coefficients of B(X) are rational),
  the eigenvalues lam_t = (t + 1)(t + s) of Lambda L on the strings of degree d - s (lang/SCLamEig.eig_center) are
  pairwise separated by units: for t' = t + r + 1,
      lam_(t') = lam_t + (r + 1)(2t + s + r + 2)                                             (lam_succ, SCLamEig.eig_step)
  so lam_t - lam_(t') is plus or minus a positive integer, hence a unit (eig_diff). With the list others t T of all
  indices below T except t (mem_others, others_ne), the Lagrange denominator prod_(t' in others t T) (lam_t - lam_(t'))
  is a unit (prodS_inv), which gives the numbers d_t and the index lists l_t asked by lefB_of_strings (sep_data).
    ofN, ofN_add, Inv1, InvNat, inv_one, inv_mul, inv_neg, lamN, pos_form, lam_succ, eig_diff, others, others_ne,
    mem_others, prodS_inv, sep_data
  Lean 4 core plus lang/SCBLag, lang/SCLamEig; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SCBLag
import lang.SCLamEig
import lib.RingTac
import lib.Semi

namespace SCBEig

open DetChain LibRing SCBLag

section
variable {R : Type} (K : CRing R)

/-- the image of a natural number. -/
def ofN : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (ofN n) K.one

theorem ofN_add (a : Nat) : ∀ b, ofN K (a + b) = K.add (ofN K a) (ofN K b)
  | 0 => by
    show ofN K a = K.add (ofN K a) K.zero
    lib_ring
  | b + 1 => by
    show K.add (ofN K (a + b)) K.one = K.add (ofN K a) (K.add (ofN K b) K.one)
    rw [ofN_add a b]
    lib_ring

/-- x has an inverse. -/
def Inv1 (x : R) : Prop := Exists fun u : R => K.mul u x = K.one

/-- every positive integer is invertible. -/
def InvNat : Prop := ∀ n : Nat, Inv1 K (ofN K (n + 1))

theorem inv_one : Inv1 K K.one := ⟨K.one, by lib_ring⟩

theorem inv_mul (x y : R) (hx : Inv1 K x) (hy : Inv1 K y) : Inv1 K (K.mul x y) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨K.mul u v, ?_⟩
  have e : K.mul (K.mul u v) (K.mul x y) = K.mul (K.mul u x) (K.mul v y) := by lib_ring
  rw [e, hu, hv]
  lib_ring

theorem inv_neg (x : R) (hx : Inv1 K x) : Inv1 K (K.neg x) := by
  obtain ⟨u, hu⟩ := hx
  refine ⟨K.neg u, ?_⟩
  have e : K.mul (K.neg u) (K.neg x) = K.mul u x := by lib_ring
  rw [e, hu]

/-- the eigenvalue (t + 1)(t + s) of Lambda L at position t of a centred string. -/
def lamN (s t : Nat) : R := ofN K ((t + 1) * (t + s))

theorem pos_form (j s r : Nat) : (r + 1) * (2 * j + s + r + 2) = (r + 1) * (2 * j + s + r + 1) + r + 1 := by
  lib_nat

theorem lam_succ (s j r : Nat) :
    lamN K s (j + r + 1) = K.add (lamN K s j) (ofN K ((r + 1) * (2 * j + s + r + 2))) := by
  show ofN K ((j + r + 1 + 1) * (j + r + 1 + s)) = K.add (ofN K ((j + 1) * (j + s))) _
  rw [SCLamEig.eig_step j s r, ofN_add]

/-- **two different positions have eigenvalues differing by a unit.** -/
theorem eig_diff (hI : InvNat K) (s j j' : Nat) (h : j ≠ j') :
    Inv1 K (K.add (lamN K s j) (K.neg (lamN K s j'))) := by
  cases SCLamSum.dich j j' with
  | inl hl =>
    obtain ⟨r, hr⟩ := hl
    cases r with
    | zero => exact (h hr.symm).elim
    | succ r =>
      subst hr
      show Inv1 K (K.add (lamN K s j) (K.neg (lamN K s (j + r + 1))))
      have e : K.add (lamN K s j) (K.neg (lamN K s (j + r + 1)))
          = K.neg (ofN K ((r + 1) * (2 * j + s + r + 1) + r + 1)) := by
        rw [lam_succ K s j r, pos_form j s r]
        lib_ring
      rw [e]
      exact inv_neg K _ (hI _)
  | inr hr =>
    obtain ⟨r, hr⟩ := hr
    subst hr
    have e : K.add (lamN K s (j' + r + 1)) (K.neg (lamN K s j'))
        = ofN K ((r + 1) * (2 * j' + s + r + 1) + r + 1) := by
      rw [lam_succ K s j' r, pos_form j' s r]
      lib_ring
    rw [e]
    exact hI _

end

/-- the indices below T other than t. -/
def others (t : Nat) : Nat → List Nat
  | 0 => []
  | T + 1 => match Nat.decEq T t with
    | isTrue _ => others t T
    | isFalse _ => T :: others t T

theorem others_ne (t : Nat) : ∀ (T t' : Nat), List.Mem t' (others t T) → t' ≠ t
  | 0, _, h => nomatch h
  | T + 1, t', h => by
    revert h
    show List.Mem t' (match Nat.decEq T t with
      | isTrue _ => others t T
      | isFalse _ => T :: others t T) → t' ≠ t
    cases Nat.decEq T t with
    | isTrue _ => exact fun h => others_ne t T t' h
    | isFalse ne =>
      intro h
      cases h with
      | head _ => exact ne
      | tail _ h' => exact others_ne t T t' h'

theorem mem_others (t : Nat) : ∀ (T t' : Nat), t' < T → t' ≠ t → List.Mem t' (others t T)
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | T + 1, t', h, hne => by
    show List.Mem t' (match Nat.decEq T t with
      | isTrue _ => others t T
      | isFalse _ => T :: others t T)
    cases Nat.decEq T t with
    | isTrue e =>
      exact mem_others t T t' (lt_of_le_ne t' T (Nat.le_of_lt_succ h) (fun et => hne (et.trans e))) hne
    | isFalse _ =>
      match Nat.decEq t' T with
      | isTrue e =>
        rw [e]
        exact List.Mem.head _
      | isFalse ne' =>
        exact List.Mem.tail _ (mem_others t T t' (lt_of_le_ne t' T (Nat.le_of_lt_succ h) ne') hne)

section
variable {R : Type} (K : CRing R)

/-- **the Lagrange denominator of position t is a unit.** -/
theorem prodS_inv (hI : InvNat K) (s t : Nat) : ∀ l : List Nat, (∀ t', List.Mem t' l → t' ≠ t) →
    Inv1 K (prodS K (lamN K s t) (lamN K s) l)
  | [], _ => inv_one K
  | t' :: l, h => by
    show Inv1 K (K.mul (K.add (lamN K s t) (K.neg (lamN K s t'))) (prodS K (lamN K s t) (lamN K s) l))
    exact inv_mul K _ _ (eig_diff K hI s t t' (fun e => h t' (List.Mem.head _) e.symm))
      (prodS_inv hI s t l (fun u hu => h u (List.Mem.tail _ hu)))

/-- **the separation data of lefB_of_strings for X = Lambda L.** -/
theorem sep_data (hI : InvNat K) (s T t : Nat) :
    (Exists fun d : R => K.mul d (prodS K (lamN K s t) (lamN K s) (others t T)) = K.one) ∧
      ∀ t', t' < T → t' ≠ t → List.Mem t' (others t T) :=
  ⟨prodS_inv K hI s t (others t T) (fun t' => others_ne t T t'), fun t' h hne => mem_others t T t' h hne⟩

end

end SCBEig

#print axioms SCBEig.ofN
#print axioms SCBEig.ofN_add
#print axioms SCBEig.Inv1
#print axioms SCBEig.InvNat
#print axioms SCBEig.inv_one
#print axioms SCBEig.inv_mul
#print axioms SCBEig.inv_neg
#print axioms SCBEig.lamN
#print axioms SCBEig.pos_form
#print axioms SCBEig.lam_succ
#print axioms SCBEig.eig_diff
#print axioms SCBEig.others
#print axioms SCBEig.others_ne
#print axioms SCBEig.mem_others
#print axioms SCBEig.prodS_inv
#print axioms SCBEig.sep_data
