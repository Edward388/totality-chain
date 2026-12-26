/-
  lang/SCBExtFour — SC_MAP step S11-B6 (B for abelian varieties, Fourier route): on the exterior algebra Λ^*(Q^(2g)) of
  lang/SCBExtSl2, the dual Lefschetz operator is also the conjugate of L by the digit map
      F : digit 0 ↔ 3 (1 ↔ x ∧ y), digits 1, 2 fixed (H^1 fixed), an involution                  (four_conj)
  on digit lists, and on Nat-indexed vectors through the coding of lang/SCBExtEnc (fourN_conj): Λ = F L F. Unlike the
  star σ of lang/SCBExtStar (which swaps x_i and y_i on H^1), F has the shape of the Fourier transform on the cohomology
  of an abelian variety (degree k to 2g − k on each factor, H^1 kept), up to signs and the identification of H^1(A) with
  H^1 of the dual by the polarisation; its algebraicity (Chern character of the Poincare bundle) is the remaining input.
    fd, fsig, fd_fd, fsig_fsig, fd_lt, fsig_valid, four_conj, fourN, fourN_enc, fourN_conj
  Lean 4 core plus lang/SCBExtNat; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtNat

namespace SCBExtFour

open DetChain LibRing SCBExtSl2 SCBExtEnc SCBExtNat

/-- the digit involution 0 ↔ 3, 1 and 2 fixed. -/
def fd : Nat → Nat
  | 0 => 3
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | n + 4 => n + 4

/-- F on digit lists. -/
def fsig : List Nat → List Nat
  | [] => []
  | d :: t => fd d :: fsig t

theorem fd_fd : ∀ d, fd (fd d) = d
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

theorem fsig_fsig : ∀ s, fsig (fsig s) = s
  | [] => rfl
  | d :: t => by
    show fd (fd d) :: fsig (fsig t) = d :: t
    rw [fd_fd d, fsig_fsig t]

theorem fd_lt : ∀ d, d < 4 → fd d < 4
  | 0, _ => lt_3_4
  | 1, _ => lt_1_4
  | 2, _ => lt_2_4
  | 3, _ => lt_0_4
  | n + 4, h => (lt4_absurd n h).elim

theorem fsig_valid : ∀ g s, Valid g s → Valid g (fsig s)
  | 0, [], _ => True.intro
  | 0, _ :: _, h => False.elim h
  | _ + 1, [], h => False.elim h
  | g + 1, d :: t, h => by
    have h' : d < 4 ∧ Valid g t := h
    exact And.intro (fd_lt d h'.1) (fsig_valid g t h'.2)

section
variable {R : Type} (K : CRing R)

/-- **Λ = F L F on digit lists.** -/
theorem four_conj : ∀ g (f : List Nat → R) s, Lg K g (fun u => f (fsig u)) (fsig s) = Λg K g f s
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | g + 1, f, d :: t => by
    have e1 : Lg K g (fun u => f (fsig (fd d :: u))) (fsig t) = Lg K g (fun u => f (d :: fsig u)) (fsig t) :=
      Lg_ext K g (fun u => f (fsig (fd d :: u))) (fun u => f (d :: fsig u)) (fun u => by
        show f (fd (fd d) :: fsig u) = f (d :: fsig u)
        rw [fd_fd d]) (fsig t)
    have ih := four_conj g (fun u => f (d :: u)) t
    have h0 : aL K (fun u => f (fsig u)) (fd d) (fsig t) = aΛ K f d t := by
      cases d with
      | zero =>
        show f (fsig (0 :: fsig t)) = f (3 :: t)
        show f (3 :: fsig (fsig t)) = f (3 :: t)
        rw [fsig_fsig t]
      | succ d1 =>
        cases d1 with
        | zero => rfl
        | succ d2 =>
          cases d2 with
          | zero => rfl
          | succ d3 =>
            cases d3 with
            | zero => rfl
            | succ _ => rfl
    show K.add (aL K (fun u => f (fsig u)) (fd d) (fsig t)) (Lg K g (fun u => f (fsig (fd d :: u))) (fsig t))
      = K.add (aΛ K f d t) (Λg K g (fun u => f (d :: u)) t)
    rw [h0, e1, ih]

/-- F on Nat-indexed vectors. -/
def fourN (g : Nat) (v : Nat → R) (i : Nat) : R := v (enc (fsig (dec g i)) (tl g i))

theorem fourN_enc (g : Nat) (v : Nat → R) (s : List Nat) (t : Nat) (hs : Valid g s) :
    fourN g v (enc s t) = v (enc (fsig s) t) := by
  have h := dec_enc g s t hs
  show v (enc (fsig (dec g (enc s t))) (tl g (enc s t))) = v (enc (fsig s) t)
  rw [h.1, h.2]

/-- **Λ = F L F on Nat-indexed vectors.** -/
theorem fourN_conj (g : Nat) (v : Nat → R) (i : Nat) : fourN g (LN K g (fourN g v)) i = ΛN K g v i := by
  have hv := fsig_valid g (dec g i) (dec_valid g i)
  have e1 : fourN g (LN K g (fourN g v)) i = Lg K g (fun s => fourN g v (enc s (tl g i))) (fsig (dec g i)) :=
    LN_enc K g (fourN g v) (fsig (dec g i)) (tl g i) hv
  have e2 : Lg K g (fun s => fourN g v (enc s (tl g i))) (fsig (dec g i))
      = Lg K g (fun u => (fun s => v (enc s (tl g i))) (fsig u)) (fsig (dec g i)) :=
    Lg_extV K g _ _ (fun u hu => fourN_enc g v u (tl g i) hu) (fsig (dec g i)) hv
  rw [e1, e2]
  exact four_conj K g (fun s => v (enc s (tl g i))) (dec g i)

end

end SCBExtFour

#print axioms SCBExtFour.fd
#print axioms SCBExtFour.fsig
#print axioms SCBExtFour.fd_fd
#print axioms SCBExtFour.fsig_fsig
#print axioms SCBExtFour.fd_lt
#print axioms SCBExtFour.fsig_valid
#print axioms SCBExtFour.four_conj
#print axioms SCBExtFour.fourN
#print axioms SCBExtFour.fourN_enc
#print axioms SCBExtFour.fourN_conj
