/-
  T330 piece 3618. found/Pnp3618 -- H67 route (i), step 8f-7x (path P6, start state): the parameters and the item list
  from the unary length.
  For a fixed exponent a the parameters of the seedless decider are polynomials in lg: s0 = lg^a (pS),
  L = (2 s0 + 1)(lg + s0) (pL), c = 8 L + 64 (pc), l = 22 (c + 2) (pl) and M = L l + c + 1 (pM), the same c, l, M as
  Pnp3615. Items grow with the level (len_mono), so every item below M is at most as long as iP L l M, and the explicit
  polynomial pB bounds the trajectory of the seed-list program of Pnp3616. Hence on 1^lg the item list
  [iP L l 0, ..., iP L l (M-1)] is one program (cf_items).
    * pPow, pS, pL, pc, pl, pM, Lz, lz, Mz, fI, fI_mono, len_mono, lwP, RP, WP, cl2, pB, pB_eq, WP_eq, cl2_eq, hB_items, hW_items, cf_items.
  CIC dependence: none.
-/
import found.Pnp3617
import found.Owf220
namespace Found.Pnp3618
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp3 (PE pe)
open Found.Owf140 (enc_len)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf274 (cf_cons2)
open Found.Owf220 (IsU cf_poly)
open Found.Pnp614 (cList)
open Found.Pnp3112 (seedL)
open Found.Pnp3610 (lwF)
open Found.Pnp3612 (RnF iP)

def pPow : Nat -> PE
  | 0 => .c 1
  | a + 1 => .mul (pPow a) .x

def pS (a : Nat) : PE := pPow a
def pL (a : Nat) : PE := .mul (.add (.mul (.c 2) (pS a)) (.c 1)) (.add .x (pS a))
def pc (a : Nat) : PE := .add (.mul (.c 8) (pL a)) (.c 64)
def pl (a : Nat) : PE := .mul (.c 22) (.add (pc a) (.c 2))
def pM (a : Nat) : PE := .add (.add (.mul (pL a) (pl a)) (pc a)) (.c 1)

def Lz (a : Nat) (z : List Bool) : Nat := pe (pL a) z.length
def lz (a : Nat) (z : List Bool) : Nat := pe (pl a) z.length
def Mz (a : Nat) (z : List Bool) : Nat := pe (pM a) z.length

/-- the closed form of an item length (Pnp3617.len_iP) as a function of its four sizes. -/
def fI (m A w R : Nat) : Nat := m + m + 2 + (A + A + 2 + (w + w + 2 + ((R + R + 2 + R) + (R + R + 2 + R) + 2 + 0)))

theorem fI_mono (m A w R m' A' w' R' : Nat) (h1 : m <= m') (h2 : A <= A') (h3 : w <= w') (h4 : R <= R') :
    fI m A w R <= fI m' A' w' R' := by
  have r1 : R + R + 2 + R <= R' + R' + 2 + R' := Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h4 h4) 2) h4
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h1 h1) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h2 h2) 2)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h3 h3) 2)
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add r1 r1) 2) 0)))

/-- **items grow with the level.** -/
theorem len_mono (L l m M : Nat) (h : m <= M) : (iP L l m).length <= (iP L l M).length := by
  rw [Found.Pnp3617.len_iP, Found.Pnp3617.len_iP]
  have hA : m * (l * L + 1) <= M * (l * L + 1) := Nat.mul_le_mul_right _ h
  have hw : lwF l L m <= lwF l L M := Nat.add_le_add hA h
  have hR : RnF l L m <= RnF l L M := Nat.mul_le_mul (Nat.add_le_add_right hw 1) hw
  exact fI_mono _ _ _ _ _ _ _ _ h hA hw hR

/-- the polynomials of lwF l L M, RnF l L M and the item length at level M. -/
def lwP (a : Nat) : PE := .add (.mul (pM a) (.add (.mul (pl a) (pL a)) (.c 1))) (pM a)
def RP (a : Nat) : PE := .mul (.add (lwP a) (.c 1)) (lwP a)
def WP (a : Nat) : PE :=
  .add (.add (.add (pM a) (pM a)) (.c 2))
    (.add (.add (.add (.mul (pM a) (.add (.mul (pl a) (pL a)) (.c 1))) (.mul (pM a) (.add (.mul (pl a) (pL a)) (.c 1)))) (.c 2))
      (.add (.add (.add (lwP a) (lwP a)) (.c 2))
        (.add (.add (.add (.add (.add (.add (RP a) (RP a)) (.c 2)) (RP a)) (.add (.add (.add (RP a) (RP a)) (.c 2)) (RP a))) (.c 2)) (.c 0))))
/-- the context length. -/
def cl2 (a : Nat) : PE := .add (.add (.add (pL a) (pL a)) (.c 2)) (.add (.add (.add (pl a) (pl a)) (.c 2)) (.c 0))
/-- the trajectory polynomial. -/
def pB (a : Nat) : PE :=
  .add (.add (.add (pM a) (pM a)) (.c 2)) (.add (.add (.add (cl2 a) (cl2 a)) (.c 2)) (.mul (pM a) (.add (.add (WP a) (WP a)) (.c 2))))

theorem pB_eq (a n : Nat) : pe (pB a) n =
    (pe (pM a) n + pe (pM a) n + 2) + (pe (cl2 a) n + pe (cl2 a) n + 2 + pe (pM a) n * (pe (WP a) n + pe (WP a) n + 2)) := rfl

theorem WP_eq (a n : Nat) : pe (WP a) n = (iP (pe (pL a) n) (pe (pl a) n) (pe (pM a) n)).length := by
  rw [Found.Pnp3617.len_iP]
  rfl

theorem cl2_eq (a n : Nat) : pe (cl2 a) n = (enc (tr (pe (pL a) n)) (enc (tr (pe (pl a) n)) [])).length := by
  rw [enc_len, enc_len, tr_len, tr_len]
  rfl

/-- the trajectory bound at the chosen parameters. -/
theorem hB_items (a : Nat) (z : List Bool) :
    (Mz a z + Mz a z + 2) + ((enc (tr (Lz a z)) (enc (tr (lz a z)) [])).length + (enc (tr (Lz a z)) (enc (tr (lz a z)) [])).length + 2 +
      Mz a z * ((iP (Lz a z) (lz a z) (Mz a z)).length + (iP (Lz a z) (lz a z) (Mz a z)).length + 2)) <= pe (pB a) z.length := by
  rw [pB_eq, WP_eq, cl2_eq]
  exact Nat.le_refl _

/-- every item below M is at most as long as the item of level M. -/
theorem hW_items (a : Nat) (z : List Bool) (k : Nat) (hk : k < Mz a z) :
    (Found.Pnp3617.hI (enc (tr k) (enc (tr (Lz a z)) (enc (tr (lz a z)) [])))).length <= (iP (Lz a z) (lz a z) (Mz a z)).length := by
  rw [Found.Pnp3617.hI_val]
  exact len_mono _ _ _ _ (Nat.le_of_lt hk)

/-- **the item list is one program on 1^lg.** -/
theorem cf_items (a : Nat) : CompF IsU (fun z => cList (fun x => x) (seedL (iP (Lz a z) (lz a z)) (Mz a z))) := by
  have cL : CompF IsU (fun z => tr (Lz a z)) := cf_poly (pL a)
  have cl : CompF IsU (fun z => tr (lz a z)) := cf_poly (pl a)
  have cM : CompF IsU (fun z => tr (Mz a z)) := cf_poly (pM a)
  have cc : CompF IsU (fun z => enc (tr (Lz a z)) (enc (tr (lz a z)) [])) :=
    cf_cons2 IsU _ _ cL (cf_cons2 IsU _ _ cl (Found.Pnp271.cf_const IsU []))
  have c := Found.Pnp3616.cf_seedC IsU Found.Pnp3617.hI Found.Pnp3617.cf_hI
    (fun z => enc (tr (Lz a z)) (enc (tr (lz a z)) [])) cc (Mz a) cM
    (fun z => (iP (Lz a z) (lz a z) (Mz a z)).length)
    (fun z _ k hk => hW_items a z k hk)
    (pB a)
    (fun z _ => hB_items a z)
  exact cf_ext IsU _ _ c (fun z _ =>
    (congrArg (cList (fun x => x)) (Found.Pnp3275.seedL_congr
      (fun k => Found.Pnp3617.hI (enc (tr k) (enc (tr (Lz a z)) (enc (tr (lz a z)) []))))
      (iP (Lz a z) (lz a z)) (fun k => Found.Pnp3617.hI_val k (Lz a z) (lz a z)) (Mz a z))).symm)

end Found.Pnp3618

#print axioms Found.Pnp3618.fI_mono
#print axioms Found.Pnp3618.len_mono
#print axioms Found.Pnp3618.pB_eq
#print axioms Found.Pnp3618.WP_eq
#print axioms Found.Pnp3618.cl2_eq
#print axioms Found.Pnp3618.hB_items
#print axioms Found.Pnp3618.hW_items
#print axioms Found.Pnp3618.cf_items
