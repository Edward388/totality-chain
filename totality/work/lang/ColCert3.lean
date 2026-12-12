/-
  lang/ColCert3 — T21 retry, cycle 811: **triangular determinants of columns given as lists, checked in O(n²)**.
    Pw            two column lists agree entrywise (no function extensionality needed)
    tri_pw, dg_pw Tri and the diagonal product respect Pw
    pw_tl         shifting the columns gd L by one row is the same as taking tails of the lists
    triL_of       a Boolean list check (heads zero, then recurse on tails) gives Tri for gd-columns
    dg_list       the diagonal product of gd-columns is the list product dgL
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.ColCert2

namespace ColCert3

open DetChain DetN DetTri

variable {R : Type} (K : CRing R)

/-- two column lists agree entrywise. -/
def Pw : List (Nat → R) → List (Nat → R) → Prop
  | [], [] => True
  | f :: fs, h :: hs => (∀ r, f r = h r) ∧ Pw fs hs
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem z0_pw : ∀ (a b : List (Nat → R)), Pw a b → Z0 K b → Z0 K a
  | [], [], _, _ => True.intro
  | f :: fs, _ :: hs, ⟨e, p⟩, ⟨z, zs⟩ =>
    show f 0 = K.zero ∧ Z0 K fs from And.intro ((e 0).trans z) (z0_pw fs hs p zs)
  | [], _ :: _, p, _ => False.elim p
  | _ :: _, [], p, _ => False.elim p

theorem pw_shc : ∀ (a b : List (Nat → R)), Pw a b → Pw (a.map shc) (b.map shc)
  | [], [], _ => True.intro
  | f :: fs, h :: hs, ⟨e, p⟩ =>
    show (∀ r, shc f r = shc h r) ∧ Pw (fs.map shc) (hs.map shc) from And.intro (fun r => e (r + 1)) (pw_shc fs hs p)
  | [], _ :: _, p => False.elim p
  | _ :: _, [], p => False.elim p

theorem tri_pw : ∀ (n : Nat) (a b : List (Nat → R)), Pw a b → Tri K n b → Tri K n a
  | 0, _, _, _, _ => True.intro
  | _ + 1, [], _, _, _ => True.intro
  | _ + 1, _ :: _, [], p, _ => False.elim p
  | n + 1, _ :: fs, _ :: hs, ⟨_, p⟩, ⟨z, t⟩ =>
    show Z0 K fs ∧ Tri K n (fs.map shc) from
      And.intro (z0_pw K fs hs p z) (tri_pw n (fs.map shc) (hs.map shc) (pw_shc fs hs p) t)

theorem dg_pw : ∀ (n : Nat) (a b : List (Nat → R)), Pw a b → dg K n a = dg K n b
  | 0, _, _, _ => rfl
  | _ + 1, [], [], _ => rfl
  | _ + 1, [], _ :: _, p => False.elim p
  | _ + 1, _ :: _, [], p => False.elim p
  | n + 1, f :: fs, h :: hs, ⟨e, p⟩ =>
    show K.mul (f 0) (dg K n (fs.map shc)) = K.mul (h 0) (dg K n (hs.map shc)) from
      congr (congrArg K.mul (e 0)) (dg_pw n (fs.map shc) (hs.map shc) (pw_shc fs hs p))

/-- the tail of a list (empty for the empty list). -/
def tl : List R → List R
  | [] => []
  | _ :: as => as

theorem shc_gd (L : List R) (r : Nat) : shc (ColCert.gd K L) r = ColCert.gd K (tl L) r :=
  match L with
  | [] => rfl
  | _ :: _ => rfl

theorem pw_tl : ∀ Ls : List (List R), Pw ((Ls.map (ColCert.gd K)).map shc) ((Ls.map tl).map (ColCert.gd K))
  | [] => True.intro
  | L :: Ls =>
    show (∀ r, shc (ColCert.gd K L) r = ColCert.gd K (tl L) r) ∧
        Pw ((Ls.map (ColCert.gd K)).map shc) ((Ls.map tl).map (ColCert.gd K)) from
      And.intro (fun r => shc_gd K L r) (pw_tl Ls)

/-- the diagonal product of list columns (fuel n). -/
def dgL : Nat → List (List R) → R
  | 0, _ => K.one
  | _ + 1, [] => K.one
  | n + 1, L :: Ls => K.mul (ColCert.gd K L 0) (dgL n (Ls.map tl))

theorem dg_list : ∀ (n : Nat) (Ls : List (List R)), dg K n (Ls.map (ColCert.gd K)) = dgL K n Ls
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, L :: Ls =>
    show K.mul (ColCert.gd K L 0) (dg K n ((Ls.map (ColCert.gd K)).map shc)) = K.mul (ColCert.gd K L 0) (dgL K n (Ls.map tl)) from
      congrArg (K.mul (ColCert.gd K L 0)) ((dg_pw K n _ _ (pw_tl K Ls)).trans (dg_list n (Ls.map tl)))

variable (beq : R → R → Bool)

/-- every list starts with zero (or is empty). -/
def zhB : List (List R) → Bool
  | [] => true
  | L :: Ls => beq (ColCert.gd K L 0) K.zero && zhB Ls

/-- lower triangularity of list columns, O(n²) to evaluate. -/
def triLB : Nat → List (List R) → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | n + 1, _ :: Ls => zhB K beq Ls && triLB n (Ls.map tl)

theorem zh_of (hbeq : ∀ a b, beq a b = true → a = b) : ∀ Ls : List (List R), zhB K beq Ls = true → Z0 K (Ls.map (ColCert.gd K))
  | [], _ => True.intro
  | L :: Ls, h =>
    let hh := ColCert2.band_split (beq (ColCert.gd K L 0) K.zero) (zhB K beq Ls) h
    show ColCert.gd K L 0 = K.zero ∧ Z0 K (Ls.map (ColCert.gd K)) from And.intro (hbeq _ _ hh.1) (zh_of hbeq Ls hh.2)

theorem triL_of (hbeq : ∀ a b, beq a b = true → a = b) :
    ∀ (n : Nat) (Ls : List (List R)), triLB K beq n Ls = true → Tri K n (Ls.map (ColCert.gd K))
  | 0, _, _ => True.intro
  | _ + 1, [], _ => True.intro
  | n + 1, _ :: Ls, h =>
    let hh := ColCert2.band_split (zhB K beq Ls) (triLB K beq n (Ls.map tl)) h
    show Z0 K (Ls.map (ColCert.gd K)) ∧ Tri K n ((Ls.map (ColCert.gd K)).map shc) from
      And.intro (zh_of K beq hbeq Ls hh.1) (tri_pw K n _ _ (pw_tl K Ls) (triL_of hbeq n (Ls.map tl) hh.2))

end ColCert3

#print axioms ColCert3.z0_pw
#print axioms ColCert3.pw_shc
#print axioms ColCert3.tri_pw
#print axioms ColCert3.dg_pw
#print axioms ColCert3.shc_gd
#print axioms ColCert3.pw_tl
#print axioms ColCert3.dg_list
#print axioms ColCert3.zh_of
#print axioms ColCert3.triL_of
