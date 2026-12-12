/-
  T330 piece 299. found/Pnp299 -- one window-clause program for every width (route W, step W4c (2)).

  Pnp273.clF reads the left neighbour cell through leftB L, which tests the cell field against the
  zero word of the fixed length L; its computability (cf_clF) is one program per L. The succinct
  tableau needs one fixed program for all L, so the zero word is computed from the field itself:
  zs |q| = cmpl (tr |q|) (zs_cmpl). leftBU and clFU are leftB and clF with this zero word; they agree
  with them on fields of length L (leftBU_eq, clFU_eq), and clFU is computed by one program on the
  indices of every width (cf_clFU, domain IdxU k = some IdxP k L).
    * xor_self, zs_cmpl, leftBU, leftBU_eq, cf_leftBU, clFU, IdxU, clFU_eq, cf_clFU.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp298

namespace Found.Pnp299

open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF fE sE fE_enc sE_enc cf_comp cf_ext cf_mono)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf226 (IsTupF sEk cf_proj cf_sEk)
open Found.Owf272 (pk)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf275 (cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Owf295 (val)
open Found.Owf305 (bitv)
open Found.Owf308 (lead inc cf_inc binB)
open Found.Owf19 (xorL)
open Found.Owf1 (beqL)
open Found.Pnp241 (selE)
open Found.Pnp253 (trk)
open Found.Pnp269 (mcat cf_mcat)
open Found.Pnp270 (pcB cf_pcB)
open Found.Pnp271 (tblT cf_look cf_const)
open Found.Pnp272 (cmpl decB cf_cmpl cf_decB leftB)
open Found.Pnp273 (idx IdxP Tb Jb Wb Bu Pp TBL clF idx_tup idx_vals)

theorem xor_self : forall n : Nat, xorL (tr n) (tr n) = Found.Owf20.zs n
  | 0 => rfl
  | n + 1 => congrArg (List.cons false) (xor_self n)

theorem zs_cmpl (n : Nat) : cmpl (tr n) = Found.Owf20.zs n := by
  show xorL (tr n) (tr (tr n).length) = _
  rw [tr_len]
  exact xor_self n

/-- The left neighbour, with the zero word taken from the field's length. -/
def leftBU (Wb Jb : List Bool) : List Bool :=
  selE Wb (decB Jb) 1 (lead [beqL Jb (cmpl (tr Jb.length))])

theorem leftBU_eq (L : Nat) (Wb Jb : List Bool) (h : Jb.length = L) : leftBU Wb Jb = leftB L Wb Jb := by
  show selE Wb (decB Jb) 1 (lead [beqL Jb (cmpl (tr Jb.length))]) =
    selE Wb (decB Jb) 1 (lead [beqL Jb (Found.Owf20.zs L)])
  rw [zs_cmpl, h]

theorem cf_leftBU (P : List Bool -> Prop) (Wf Jf : List Bool -> List Bool) (cw : CompF P Wf)
    (cj : CompF P Jf) : CompF P (fun z => leftBU (Wf z) (Jf z)) := by
  have cZ : CompF P (fun z => cmpl (tr (Jf z).length)) :=
    cf_cmpl P _ (cf_comp P (fun _ => True) Jf (fun y => tr y.length) cj (cf_len _) (fun _ _ => True.intro))
  have cB : CompF P (fun z => tr (bitv (beqL (Jf z) (cmpl (tr (Jf z).length))))) :=
    Found.Owf310.cf_eq2 P Jf (fun z => cmpl (tr (Jf z).length)) cj cZ
  have cL : CompF P (fun z => tr (lead [beqL (Jf z) (cmpl (tr (Jf z).length))])) :=
    cf_ext P _ _ cB (fun z _ => by
      cases beqL (Jf z) (cmpl (tr (Jf z).length)) <;> rfl)
  exact cf_selS P Wf (fun z => decB (Jf z)) (fun _ => 1) (fun z => lead [beqL (Jf z) (cmpl (tr (Jf z).length))])
    cw (cf_decB P Jf cj) (cf_one P) cL

section
variable (delta : List Bool -> Nat -> Bool) (k : Nat)

/-- clF with the uniform left neighbour. -/
def clFU (z : List Bool) : List Bool :=
  mcat pcB (enc (Tb z) (enc (leftBU (Wb z) (Jb z)) [])) (Pp z) 0 k ++
    (mcat pcB (enc (Tb z) (enc (Jb z) [])) (dp k (Pp z)) 0 k ++
      (mcat pcB (enc (Tb z) (enc (inc (Jb z)) [])) (dp k (dp k (Pp z))) 0 k ++
        enc (enc (tk 1 (dp (k * val (Pp z) + (Bu z).length) (TBL delta k))) (enc (inc (Tb z)) (enc (Jb z) (Bu z)))) []))

def IdxU (z : List Bool) : Prop := Exists fun L => IdxP k L z

end

theorem clFU_eq (delta : List Bool -> Nat -> Bool) (k L : Nat) (z : List Bool) (h : IdxP k L z) :
    clFU delta k z = clF delta k L z := by
  have ⟨t, j, W, b, p, hz, _⟩ := h
  have hj : (Jb z).length = L := by
    rw [hz, (idx_vals L t j W b p).2.1]
    exact Found.Owf308.binB_len L j
  show _ = mcat pcB (enc (Tb z) (enc (leftB L (Wb z) (Jb z)) [])) (Pp z) 0 k ++ _
  rw [<- leftBU_eq L (Wb z) (Jb z) hj]
  rfl

theorem cf_clFU (delta : List Bool -> Nat -> Bool) (k : Nat) : CompF (IdxU k) (clFU delta k) := by
  have hT : forall z, IdxU k z -> IsTupF 4 z := fun z h =>
    match h with
    | Exists.intro L (Exists.intro t (Exists.intro j (Exists.intro W (Exists.intro b (Exists.intro p hz))))) => by
      rw [hz.1]; exact idx_tup L t j W b p
  have cpk : forall i d, (i + 1) + d = 4 -> CompF (IdxU k) (pk i) := fun i d hid =>
    cf_mono (IsTupF (i + 1)) (IdxU k) (pk i) (cf_proj i) (fun z h => by
      have h4 := hT z h
      rw [<- hid] at h4
      exact Found.Owf227.tup_down d (i + 1) z h4)
  have cT : CompF (IdxU k) Tb := cpk 0 3 rfl
  have cJ : CompF (IdxU k) Jb := cpk 1 2 rfl
  have cW : CompF (IdxU k) Wb := cpk 2 1 rfl
  have cB : CompF (IdxU k) Bu := cpk 3 0 rfl
  have cP : CompF (IdxU k) Pp := cf_mono (IsTupF 4) (IdxU k) (sEk 4) (cf_sEk 4) hT
  have ck : CompF (IdxU k) (fun _ => tr k) := trk _ k
  have cP1 : CompF (IdxU k) (fun z => dp k (Pp z)) := cf_dp2 _ _ _ ck cP (fun _ => k) (fun _ _ => rfl)
  have cP2 : CompF (IdxU k) (fun z => dp k (dp k (Pp z))) := cf_dp2 _ _ _ ck cP1 (fun _ => k) (fun _ _ => rfl)
  have cIJ : CompF (IdxU k) (fun z => inc (Jb z)) :=
    cf_comp _ (fun _ => True) Jb inc cJ (cf_inc _) (fun _ _ => True.intro)
  have cIT : CompF (IdxU k) (fun z => inc (Tb z)) :=
    cf_comp _ (fun _ => True) Tb inc cT (cf_inc _) (fun _ _ => True.intro)
  have mA := cf_mcat (IdxU k) pcB (fun z => enc (Tb z) (enc (leftBU (Wb z) (Jb z)) [])) Pp (fun _ => k)
    (cf_cons2 _ _ _ cT (cf_cons2 _ _ _ (cf_leftBU _ Wb Jb cW cJ) (cf_nil _))) cP ck cf_pcB
  have mB := cf_mcat (IdxU k) pcB (fun z => enc (Tb z) (enc (Jb z) [])) (fun z => dp k (Pp z)) (fun _ => k)
    (cf_cons2 _ _ _ cT (cf_cons2 _ _ _ cJ (cf_nil _))) cP1 ck cf_pcB
  have mC := cf_mcat (IdxU k) pcB (fun z => enc (Tb z) (enc (inc (Jb z)) [])) (fun z => dp k (dp k (Pp z)))
    (fun _ => k) (cf_cons2 _ _ _ cT (cf_cons2 _ _ _ cIJ (cf_nil _))) cP2 ck cf_pcB
  have cBl : CompF (IdxU k) (fun z => tr (Bu z).length) :=
    cf_comp _ (fun _ => True) Bu (fun y => tr y.length) cB (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have cLk := cf_look delta (k + (k + k)) k (IdxU k) Pp (fun z => (Bu z).length) cP cBl (fun z h =>
    match h with
    | Exists.intro L (Exists.intro t (Exists.intro j (Exists.intro W (Exists.intro b (Exists.intro p hz))))) => by
      rw [hz.1, (idx_vals L t j W b p).2.2.2.2]; exact hz.2.2.2)
  have cLit := cf_cons2 _ _ _ (cf_cons2 _ _ _ cLk (cf_cons2 _ _ _ cIT (cf_cons2 _ _ _ cJ cB))) (cf_nil (IdxU k))
  exact cf_app2 _ _ _ mA (cf_app2 _ _ _ mB (cf_app2 _ _ _ mC cLit))

end Found.Pnp299

#print axioms Found.Pnp299.xor_self
#print axioms Found.Pnp299.zs_cmpl
#print axioms Found.Pnp299.leftBU_eq
#print axioms Found.Pnp299.cf_leftBU
#print axioms Found.Pnp299.clFU_eq
#print axioms Found.Pnp299.cf_clFU
