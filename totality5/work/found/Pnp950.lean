/-
  T330 piece 950. found/Pnp950 -- the read step of the circuit machine, computed (route (a)-3,
  CVP in P_RM, step 9: the step rdN of Pnp932 on the packed state, with the unary index decoded by
  lead and readUn of Pnp240).

  For any r, either no zero follows the leading ones of r (dp (lead r) r is empty and decU r is
  none) or a zero follows them (decU r = some (lead r, rest), rest the second part of readUn r)
  (dec_cases). RD z branches on the first three code bits; the input and wire reads use lead,
  readUn and the bit read of Pnp935. On a packed state in mode rd, RD z is the packed result of
  rdN (rd_val); RD is computed on packed states (cf_RD).
    * rC, uC, RD; dec_cases, fff_case, fft_case, rd_val, cf_rC, cf_lr, cf_uC, cf_rest, cf_RD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp947
import found.Pnp935
import found.Pnp240

namespace Found.Pnp950

open Found.Pnp23 (tr)
open Found.Owf9 (tl)
open Found.Owf37 (dp)
open Found.Owf219 (CompF cf_ext cf_id cf_comp)
open Found.Owf274 (cf_app2)
open Found.Owf275 (cf_dp2 cf_tl2)
open Found.Owf308 (lead cf_lead)
open Found.Pnp238 (readUn)
open Found.Pnp240 (dp0 ru1 ru2 cf_ru2)
open Found.Pnp271 (cf_const)
open Found.Pnp679 (rdW)
open Found.Pnp760 (decU)
open Found.Pnp932 (rdN)
open Found.Pnp935 (cf_rdW)
open Found.Pnp938 (encZ ZP gX gH gC gK gV gX_val gH_val gC_val gK_val gV_val cf_gX cf_gH cf_gC cf_gK cf_gV cf_pack)
open Found.Pnp941 (br3 cf_br3)

theorem dec_cases : forall r : List Bool,
    (dp (lead r) r = [] /\ decU r = none) \/
      (Exists fun s => dp (lead r) r = false :: s /\ decU r = some (lead r, s) /\ (readUn r).2 = s)
  | [] => Or.inl ⟨rfl, rfl⟩
  | false :: r => Or.inr ⟨r, rfl, rfl, rfl⟩
  | true :: r => by
    cases dec_cases r with
    | inl h =>
      obtain ⟨h1, h2⟩ := h
      refine Or.inl ⟨h1, ?_⟩
      show (match decU r with
        | none => none
        | some (i, r') => some (i + 1, r')) = none
      rw [h2]
    | inr h =>
      obtain ⟨s, h1, h2, h3⟩ := h
      refine Or.inr ⟨s, h1, ?_, h3⟩
      show (match decU r with
        | none => none
        | some (i, r') => some (i + 1, r')) = some (lead r + 1, s)
      rw [h2]

/-- The code after its first three bits, and the place after the leading ones of it. -/
def rC (z : List Bool) : List Bool := tl (tl (tl (gC z)))
def uC (z : List Bool) : List Bool := dp (lead (rC z)) (rC z)

theorem fff_case (xl : List Bool) (v : Bool) (kb vs r : List Bool) :
    br3 (dp (lead r) r) (encZ xl ([false, true] ++ [rdW xl (lead r)], (readUn r).2, kb, vs))
      (encZ xl ([false, false, v], false :: false :: false :: r, kb, vs))
      (encZ xl ([false, false, v], false :: false :: false :: r, kb, vs)) =
      encZ xl (rdN xl v kb vs (false :: false :: false :: r)) := by
  show _ = encZ xl (match decU r with
    | none => ([false, false, v], false :: false :: false :: r, kb, vs)
    | some (i, r') => ([false, true, rdW xl i], r', kb, vs))
  cases dec_cases r with
  | inl h => rw [h.1, h.2]; rfl
  | inr h =>
    obtain ⟨s, h1, h2, h3⟩ := h
    rw [h1, h2, h3]; rfl

theorem fft_case (xl : List Bool) (v : Bool) (kb vs r : List Bool) :
    br3 (dp (lead r) r) (encZ xl ([false, true] ++ [rdW vs (lead r)], (readUn r).2, kb, vs))
      (encZ xl ([false, false, v], false :: false :: true :: r, kb, vs))
      (encZ xl ([false, false, v], false :: false :: true :: r, kb, vs)) =
      encZ xl (rdN xl v kb vs (false :: false :: true :: r)) := by
  show _ = encZ xl (match decU r with
    | none => ([false, false, v], false :: false :: true :: r, kb, vs)
    | some (w, r') => ([false, true, rdW vs w], r', kb, vs))
  cases dec_cases r with
  | inl h => rw [h.1, h.2]; rfl
  | inr h =>
    obtain ⟨s, h1, h2, h3⟩ := h
    rw [h1, h2, h3]; rfl

def RD (z : List Bool) : List Bool :=
  br3 (gC z)
    (br3 (tl (gC z))
      (br3 (tl (tl (gC z)))
        (br3 (uC z) (encZ (gX z) ([false, true] ++ [rdW (gX z) (lead (rC z))], (readUn (rC z)).2, gK z, gV z)) z z)
        (br3 (uC z) (encZ (gX z) ([false, true] ++ [rdW (gV z) (lead (rC z))], (readUn (rC z)).2, gK z, gV z)) z z)
        z)
      (br3 (tl (tl (gC z)))
        (encZ (gX z) ([false, true, false], rC z, gK z, gV z))
        (encZ (gX z) ([false, true, true], rC z, gK z, gV z))
        z)
      z)
    (br3 (tl (gC z))
      (br3 (tl (tl (gC z)))
        (encZ (gX z) (gH z, rC z, [false, false, false] ++ gK z, gV z))
        (encZ (gX z) (gH z, rC z, [false, false, true] ++ gK z, gV z))
        z)
      (br3 (tl (tl (gC z)))
        (encZ (gX z) (gH z, rC z, [true, false, false] ++ gK z, gV z))
        z
        z)
      z)
    z

theorem rd_val (xl : List Bool) (v : Bool) (c kb vs : List Bool) :
    RD (encZ xl ([false, false, v], c, kb, vs)) = encZ xl (rdN xl v kb vs c) := by
  unfold RD uC rC
  rw [gX_val, gH_val, gC_val, gK_val, gV_val]
  cases c with
  | nil => rfl
  | cons a r =>
    cases r with
    | nil => cases a <;> rfl
    | cons b r =>
      cases r with
      | nil => cases a <;> cases b <;> rfl
      | cons d r =>
        cases a with
        | false =>
          cases b with
          | false =>
            cases d with
            | false => exact fff_case xl v kb vs r
            | true => exact fft_case xl v kb vs r
          | true => cases d <;> rfl
        | true => cases b <;> cases d <;> rfl

theorem cf_rC : CompF ZP rC := cf_tl2 ZP _ (cf_tl2 ZP _ (cf_tl2 ZP gC cf_gC))

theorem cf_lr : CompF ZP (fun z => tr (lead (rC z))) :=
  cf_comp ZP (fun _ => True) rC (fun y => tr (lead y)) cf_rC (cf_lead _) (fun _ _ => True.intro)

theorem cf_uC : CompF ZP uC :=
  cf_dp2 ZP (fun z => tr (lead (rC z))) rC cf_lr cf_rC (fun z => lead (rC z)) (fun _ _ => rfl)

theorem cf_rest : CompF ZP (fun z => (readUn (rC z)).2) :=
  cf_comp ZP (fun _ => True) rC (fun y => (readUn y).2) cf_rC (cf_ru2 _) (fun _ _ => True.intro)

theorem cf_RD : CompF ZP RD := by
  have cZ : CompF ZP (fun z => z) := cf_id ZP
  have cT1 : CompF ZP (fun z => tl (gC z)) := cf_tl2 ZP gC cf_gC
  have cT2 : CompF ZP (fun z => tl (tl (gC z))) := cf_tl2 ZP _ cT1
  have cRx : CompF ZP (fun z => [rdW (gX z) (lead (rC z))]) :=
    cf_rdW ZP gX (fun z => tr (lead (rC z))) (fun z => lead (rC z)) cf_gX cf_lr (fun _ _ => rfl)
  have cRv : CompF ZP (fun z => [rdW (gV z) (lead (rC z))]) :=
    cf_rdW ZP gV (fun z => tr (lead (rC z))) (fun z => lead (rC z)) cf_gV cf_lr (fun _ _ => rfl)
  have a1 := cf_pack ZP gX (fun z => [false, true] ++ [rdW (gX z) (lead (rC z))]) (fun z => (readUn (rC z)).2) gK gV
    cf_gX (cf_app2 ZP _ _ (cf_const ZP _) cRx) cf_rest cf_gK cf_gV
  have a2 := cf_pack ZP gX (fun z => [false, true] ++ [rdW (gV z) (lead (rC z))]) (fun z => (readUn (rC z)).2) gK gV
    cf_gX (cf_app2 ZP _ _ (cf_const ZP _) cRv) cf_rest cf_gK cf_gV
  have a3 := cf_pack ZP gX (fun _ => [false, true, false]) rC gK gV cf_gX (cf_const ZP _) cf_rC cf_gK cf_gV
  have a4 := cf_pack ZP gX (fun _ => [false, true, true]) rC gK gV cf_gX (cf_const ZP _) cf_rC cf_gK cf_gV
  have a5 := cf_pack ZP gX gH rC (fun z => [false, false, false] ++ gK z) gV cf_gX cf_gH cf_rC
    (cf_app2 ZP _ _ (cf_const ZP _) cf_gK) cf_gV
  have a6 := cf_pack ZP gX gH rC (fun z => [false, false, true] ++ gK z) gV cf_gX cf_gH cf_rC
    (cf_app2 ZP _ _ (cf_const ZP _) cf_gK) cf_gV
  have a7 := cf_pack ZP gX gH rC (fun z => [true, false, false] ++ gK z) gV cf_gX cf_gH cf_rC
    (cf_app2 ZP _ _ (cf_const ZP _) cf_gK) cf_gV
  exact cf_br3 ZP gC _ _ _ cf_gC
    (cf_br3 ZP _ _ _ _ cT1
      (cf_br3 ZP _ _ _ _ cT2 (cf_br3 ZP _ _ _ _ cf_uC a1 cZ cZ) (cf_br3 ZP _ _ _ _ cf_uC a2 cZ cZ) cZ)
      (cf_br3 ZP _ _ _ _ cT2 a3 a4 cZ) cZ)
    (cf_br3 ZP _ _ _ _ cT1 (cf_br3 ZP _ _ _ _ cT2 a5 a6 cZ) (cf_br3 ZP _ _ _ _ cT2 a7 cZ cZ) cZ) cZ

end Found.Pnp950

#print axioms Found.Pnp950.dec_cases
#print axioms Found.Pnp950.fff_case
#print axioms Found.Pnp950.fft_case
#print axioms Found.Pnp950.rd_val
#print axioms Found.Pnp950.cf_rC
#print axioms Found.Pnp950.cf_lr
#print axioms Found.Pnp950.cf_uC
#print axioms Found.Pnp950.cf_rest
#print axioms Found.Pnp950.cf_RD
