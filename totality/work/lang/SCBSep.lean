/-
  lang/SCBSep — SC_MAP step S11-B5e: the separation data of lang/SCBAsm.lefB_of_strings for X = Lambda L as
  functions, without choice. lang/SCBEig.sep_data gives, for each index t, some d_t with
  d_t prod_(t' in others t T) (lam_t - lam_(t')) = 1; lefB_of_strings needs d as a function of t. Given the inverses
  of the positive integers as a function inv (inv n (n + 1) = 1, as in Q), the inverse of each difference is written
  down: with gap a b = b - a - 1 for a < b (gap_spec), lam_t - lam_(t + g + 1) = -(P + 1) for an explicit P (diff_up),
  so invD t t' = -inv P or inv P according to the order of t and t' (invD_spec), and the product of these over the
  other indices inverts the Lagrange denominator (prodInv_spec). Fed into lefB_of_strings with c_t = cN_t + 1 and
  u_t = inv cN_t, B(X) follows from the eigen-string data alone: eigenvectors w_t of X with eigenvalue
  (t + 1)(t + s) summing to v, the same for L^s v, and Lambda^s L^s w_t = (cN_t + 1) w_t          (lefB_of_lam).
    nzero_add, succ_add3, gap, gap_spec, Pn, diff_up, invD, invD_spec, prodInv, prodInv_spec, lefB_of_lam
  Lean 4 core plus lang/SCBAsm, lang/SCBEig; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBAsm
import lang.SCBEig
import lib.RingTac

namespace SCBSep

open DetChain LibRing LibSum SCBDef SCBInv SCBLag
open SCBEig (ofN lamN others)

theorem nzero_add : ∀ b : Nat, 0 + b = b
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (nzero_add b)

theorem succ_add3 (a : Nat) : ∀ g : Nat, a + 1 + g = a + g + 1
  | 0 => rfl
  | g + 1 => congrArg Nat.succ (succ_add3 a g)

/-- b - a - 1 for a < b, by structural recursion. -/
def gap : Nat → Nat → Nat
  | _, 0 => 0
  | 0, b + 1 => b
  | a + 1, b + 1 => gap a b

theorem gap_spec : ∀ a b : Nat, a < b → a + gap a b + 1 = b
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, b + 1, _ => show 0 + b + 1 = b + 1 from congrArg (· + 1) (nzero_add b)
  | a + 1, b + 1, h => show a + 1 + gap a b + 1 = b + 1 from
      congrArg (· + 1) ((succ_add3 a (gap a b)).trans (gap_spec a b (Nat.lt_of_succ_lt_succ h)))

/-- the integer P with lam_j - lam_(j+g+1) = -(P + 1). -/
def Pn (s j g : Nat) : Nat := (g + 1) * (2 * j + s + g + 1) + g

section
variable {R : Type} (K : CRing R)

theorem diff_up (s j g : Nat) :
    K.add (lamN K s j) (K.neg (lamN K s (j + g + 1))) = K.neg (ofN K (Pn s j g + 1)) := by
  show _ = K.neg (ofN K ((g + 1) * (2 * j + s + g + 1) + g + 1))
  rw [SCBEig.lam_succ K s j g, SCBEig.pos_form j s g]
  lib_ring

/-- the inverse of lam_t - lam_(t'), written down from inv. -/
def invD (inv : Nat → R) (s t t' : Nat) : R :=
  match Nat.decLt t t' with
  | isTrue _ => K.neg (inv (Pn s t (gap t t')))
  | isFalse _ => inv (Pn s t' (gap t' t))

theorem invD_spec (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) (s t t' : Nat) (hne : t ≠ t') :
    K.mul (invD K inv s t t') (K.add (lamN K s t) (K.neg (lamN K s t'))) = K.one := by
  show K.mul (match Nat.decLt t t' with
    | isTrue _ => K.neg (inv (Pn s t (gap t t')))
    | isFalse _ => inv (Pn s t' (gap t' t))) _ = K.one
  cases Nat.decLt t t' with
  | isTrue hlt =>
    show K.mul (K.neg (inv (Pn s t (gap t t')))) (K.add (lamN K s t) (K.neg (lamN K s t'))) = K.one
    have key : ∀ g, t + g + 1 = t' →
        K.add (lamN K s t) (K.neg (lamN K s t')) = K.neg (ofN K (Pn s t g + 1)) := by
      intro g hg
      subst hg
      exact diff_up K s t g
    rw [key (gap t t') (gap_spec t t' hlt),
      show K.mul (K.neg (inv (Pn s t (gap t t')))) (K.neg (ofN K (Pn s t (gap t t') + 1)))
        = K.mul (inv (Pn s t (gap t t'))) (ofN K (Pn s t (gap t t') + 1)) from by lib_ring]
    exact hinv _
  | isFalse hn =>
    have hle : t' ≤ t := match Nat.lt_or_ge t t' with
      | Or.inl hl => absurd hl hn
      | Or.inr hge => hge
    have hlt : t' < t := lt_of_le_ne t' t hle (fun e => hne e.symm)
    show K.mul (inv (Pn s t' (gap t' t))) (K.add (lamN K s t) (K.neg (lamN K s t'))) = K.one
    have key : ∀ g, t' + g + 1 = t →
        K.add (lamN K s t) (K.neg (lamN K s t')) = ofN K (Pn s t' g + 1) := by
      intro g hg
      subst hg
      have e := diff_up K s t' g
      rw [show K.add (lamN K s (t' + g + 1)) (K.neg (lamN K s t'))
          = K.neg (K.add (lamN K s t') (K.neg (lamN K s (t' + g + 1)))) from by lib_ring, e]
      lib_ring
    rw [key (gap t' t) (gap_spec t' t hlt)]
    exact hinv _

/-- the product of the inverses over a list of indices. -/
def prodInv (inv : Nat → R) (s t : Nat) : List Nat → R
  | [] => K.one
  | t' :: l => K.mul (invD K inv s t t') (prodInv inv s t l)

/-- **the product of the written-down inverses inverts the Lagrange denominator.** -/
theorem prodInv_spec (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) (s t : Nat) :
    ∀ l : List Nat, (∀ t', List.Mem t' l → t' ≠ t) →
      K.mul (prodInv K inv s t l) (prodS K (lamN K s t) (lamN K s) l) = K.one
  | [], _ => by
    show K.mul K.one K.one = K.one
    lib_ring
  | t' :: l, h => by
    show K.mul (K.mul (invD K inv s t t') (prodInv K inv s t l))
      (K.mul (K.add (lamN K s t) (K.neg (lamN K s t'))) (prodS K (lamN K s t) (lamN K s) l)) = K.one
    rw [show K.mul (K.mul (invD K inv s t t') (prodInv K inv s t l))
        (K.mul (K.add (lamN K s t) (K.neg (lamN K s t'))) (prodS K (lamN K s t) (lamN K s) l))
        = K.mul (K.mul (invD K inv s t t') (K.add (lamN K s t) (K.neg (lamN K s t'))))
          (K.mul (prodInv K inv s t l) (prodS K (lamN K s t) (lamN K s) l)) from by lib_ring,
      invD_spec K inv hinv s t t' (fun e => h t' (List.Mem.head _) e.symm),
      prodInv_spec inv hinv s t l (fun u hu => h u (List.Mem.tail _ hu))]
    lib_ring

/-- **B(X) from eigen-strings of X with eigenvalues (t + 1)(t + s) and positive integer constants.** -/
theorem lefB_of_lam (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one)
    (C : CorrData R) (hC : AlgClosed (toSemi K) C) (hS : AlgScal (toSemi K) C)
    (hD : DiagAx (toSemi K) C) (hL : LAx (toSemi K) C)
    (G : (Nat → R) → Nat → R) (hG : AlgOp (toSemi K) C G)
    (X : (Nat → R) → Nat → R) (hXa : AlgOp (toSemi K) C X) (hX : Lin1 K X)
    (hstr : ∀ i, i ≤ C.d → Exists fun T : Nat => Exists fun cN : Nat → Nat =>
      Exists fun w : Nat → (Nat → R) → Nat → R =>
        ∀ v, C.Deg i v →
          (∀ t j, X (w t v) j = K.mul (lamN K (C.d - i) t) (w t v j)) ∧
          (∀ j, v j = sumV K (fun t => w t v) T j) ∧
          (∀ t j, X (Lpow C (C.d - i) (w t v)) j = K.mul (lamN K (C.d - i) t) (Lpow C (C.d - i) (w t v) j)) ∧
          (∀ j, Lpow C (C.d - i) v j = sumV K (fun t => Lpow C (C.d - i) (w t v)) T j) ∧
          (∀ t, t < T → ∀ k, k < C.n →
            lamPow G (C.d - i) (Lpow C (C.d - i) (w t v)) k = K.mul (ofN K (cN t + 1)) (w t v k))) :
    LefB (toSemi K) C :=
  SCBAsm.lefB_of_strings K C hC hS hD hL G hG X hXa hX (fun i hi =>
    match hstr i hi with
    | ⟨T, cN, w, hv⟩ =>
      ⟨T, lamN K (C.d - i), fun t => others t T, fun t => prodInv K inv (C.d - i) t (others t T),
        fun t => ofN K (cN t + 1), fun t => inv (cN t), w,
        fun t _ t' ht' hne => SCBEig.mem_others t T t' ht' hne,
        fun t _ => prodInv_spec K inv hinv (C.d - i) t (others t T) (fun t' => SCBEig.others_ne t T t'),
        fun t _ => hinv (cN t), hv⟩)

end

end SCBSep

#print axioms SCBSep.nzero_add
#print axioms SCBSep.succ_add3
#print axioms SCBSep.gap
#print axioms SCBSep.gap_spec
#print axioms SCBSep.Pn
#print axioms SCBSep.diff_up
#print axioms SCBSep.invD
#print axioms SCBSep.invD_spec
#print axioms SCBSep.prodInv
#print axioms SCBSep.prodInv_spec
#print axioms SCBSep.lefB_of_lam
