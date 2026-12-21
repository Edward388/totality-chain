/-
  T330 piece 2166. found/Pnp2166 -- the instruction lists of the zero-field list and of the header branch
  (route (a)-2, concrete checker H10 step (v), part (E6) F6d). ZListL lists one zero-field block (ZFAtL,
  Pnp2164) per item, each starting where the one before ends; zEnd is where the list ends. zlist_of_code: a
  program holding ZListL at o has the layout ZListAt (Pnp2150) at o with end zEnd. HdrBrL is the header
  branch (Pnp2152): the zero-field list of the header items, the count pop and push back, and the zero
  field at the claimed-set pointer. hdr_of_code: a program holding HdrBrL at o has HdrBrAt at o.

  zEnd, ZListL, zlist_len, zlist_of_code, HdrBrL, hdr_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2165

namespace Found.Pnp2166

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1929 (code_app code_cons)
open Found.Pnp2150 (ZIt ZListAt)
open Found.Pnp2151 (aB hdrL)
open Found.Pnp2152 (HdrBrAt)
open Found.Pnp2164 (ZFAtL ZFAtL_len ZFAt_of_code)

def zEnd : List ZIt -> Nat -> Nat
  | [], o => o
  | it :: l, o => zEnd l (o + it.1.length + 27)

def ZListL (k G D Nn : Nat) : List ZIt -> Nat -> List IIns
  | [], _ => []
  | it :: l, o => ZFAtL o k it.2.1 G D it.1 (o + it.1.length + 27) Nn ++ ZListL k G D Nn l (o + it.1.length + 27)

theorem zlist_len (k G D Nn : Nat) : forall (l : List ZIt) (o : Nat), o + (ZListL k G D Nn l o).length = zEnd l o
  | [], _ => rfl
  | it :: l, o => by
    show o + (ZFAtL o k it.2.1 G D it.1 (o + it.1.length + 27) Nn ++ ZListL k G D Nn l (o + it.1.length + 27)).length =
      zEnd l (o + it.1.length + 27)
    rw [Found.Pnp668.len_app, ZFAtL_len, <- Nat.add_assoc, <- Nat.add_assoc]
    exact zlist_len k G D Nn l _

theorem zlist_of_code (q : List IIns) (k G D Nn : Nat) : forall (l : List ZIt) (o : Nat), CodeAt q o (ZListL k G D Nn l o) ->
    ZListAt q k G D (zEnd l o) Nn l o
  | [], _, _ => rfl
  | it :: l, o, h => by
    obtain ⟨c1, c2⟩ := code_app q o _ _ h
    rw [ZFAtL_len, <- Nat.add_assoc] at c2
    exact ⟨o + it.1.length + 27, ZFAt_of_code q o k it.2.1 G D it.1 _ Nn c1, zlist_of_code q k G D Nn l _ c2⟩

def HdrBrL (o k G D Nj Ss Sw K s W Acc Rej : Nat) (psK Ps : Nat -> List Bool) (ps pj : List Bool) : List IIns :=
  ZListL k G D Rej (hdrL psK Ps ps s W Ss Sw K) o ++
    (.base (.pop Nj Rej Rej (zEnd (hdrL psK Ps ps s W Ss Sw K) o + 1)) :: .base (.push Nj true) ::
      ZFAtL (zEnd (hdrL psK Ps ps s W Ss Sw K) o + 2) k Sw G D (aB (binV pj + 0 * W)) Acc Rej)

theorem hdr_of_code (q : List IIns) (o k G D Nj Ss Sw K s W Acc Rej : Nat) (psK Ps : Nat -> List Bool) (ps pj : List Bool)
    (h : CodeAt q o (HdrBrL o k G D Nj Ss Sw K s W Acc Rej psK Ps ps pj)) :
    HdrBrAt q o k G D Nj Ss Sw K s W (zEnd (hdrL psK Ps ps s W Ss Sw K) o) Acc Rej psK Ps ps pj := by
  obtain ⟨c1, c2⟩ := code_app q o _ _ h
  rw [zlist_len] at c2
  obtain ⟨i1, c3⟩ := code_cons q _ _ _ c2
  obtain ⟨i2, c4⟩ := code_cons q _ _ _ c3
  rw [Nat.add_assoc] at c4
  exact ⟨zlist_of_code q k G D Rej _ o c1, i1, i2, ZFAt_of_code q _ k Sw G D _ Acc Rej c4⟩

end Found.Pnp2166

#print axioms Found.Pnp2166.zEnd
#print axioms Found.Pnp2166.ZListL
#print axioms Found.Pnp2166.zlist_len
#print axioms Found.Pnp2166.zlist_of_code
#print axioms Found.Pnp2166.HdrBrL
#print axioms Found.Pnp2166.hdr_of_code
