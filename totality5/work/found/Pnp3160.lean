/-
  T330 piece 3160. found/Pnp3160 -- H67 route (i), MagU piece MU3c-28b-6l: the seed and threshold readers from the round
  context. The round input enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps) carries the context c''.
  When c'' = enc (tr hh) (enc (cList id gs) rest), the threshold reader hR reads hh and the seed reader gR reads the
  m-th entry of gs (selS), by dropping m pairs with the field reader of Pnp2182 (cf_fldV). Both are programs on every
  round input (cf_gR, cf_hR), and on such a context they return hh and selS gs m (hR_val, gR_val).
    * selS, sEk_sel, xG, gR, hR, ctxG, cf_xG, xG_le, cf_gR, cf_hR, xG_val, gR_val, hR_val.
  CIC dependence: none.
-/
import found.Pnp3147
import found.Pnp2182
import found.Pnp1013
namespace Found.Pnp3160
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET sEkT)
open Found.Pnp3127 (cf_c)
open Found.Pnp3139 (stQ)
open Found.Pnp3147 (QIn)

/-- the k-th entry of a list of strings (empty past the end). -/
def selS : List (List Bool) -> Nat -> List Bool
  | [], _ => []
  | x :: _, 0 => x
  | _ :: l, k + 1 => selS l k

theorem sEk_sel : forall (m : Nat) (gs : List (List Bool)), m < gs.length ->
    fET (sEkT m (cList (fun x => x) gs)) = selS gs m
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, x :: l, _ => fET_enc x (cList (fun x => x) l)
  | m + 1, x :: l, h => by
    show fET (sEkT m (sET (enc x (cList (fun x => x) l)))) = selS l m
    rw [sET_enc]
    exact sEk_sel m l (Nat.lt_of_succ_lt_succ h)

/-- the coded seed table: the second field of the context c''. -/
def xG (z : List Bool) : List Bool := fET (sET (sET (sET (sET (sET (fET (sET (sET z))))))))

/-- the seed reader: the m-th entry of the seed table, m read from the first field. -/
def gR (z : List Bool) : List Bool := fET (sEkT (fET z).length (xG z))

/-- the threshold reader: the first field of the context c''. -/
def hR (z : List Bool) : Nat := (fET (sET (sET (sET (sET (fET (sET (sET z)))))))).length

theorem cf_xG : CompF (fun _ => True) xG :=
  cf_c _ fET (cf_c _ sET (cf_c _ sET (cf_c _ sET (cf_c _ sET (cf_c _ sET (cf_c _ fET (cf_c sET sET cf_sET cf_sET) cf_fET)
    cf_sET) cf_sET) cf_sET) cf_sET) cf_sET) cf_fET

theorem xG_le (z : List Bool) : (xG z).length <= z.length := by
  have l := Found.Pnp2182.len_sET
  have f := Found.Pnp1013.fET_le
  exact Nat.le_trans (f _) (Nat.le_trans (l _) (Nat.le_trans (l _) (Nat.le_trans (l _) (Nat.le_trans (l _)
    (Nat.le_trans (l _) (Nat.le_trans (f _) (Nat.le_trans (l _) (l _))))))))

theorem qin_fst (z : List Bool) (hz : QIn z) : fET z = tr (fET z).length := by
  have ⟨m, _, _, _, _, _, _, _, e, _⟩ := hz
  rw [e, fET_enc, tr_len]

/-- **the seed reader is a program on round inputs.** -/
theorem cf_gR : CompF QIn gR :=
  Found.Pnp2182.cf_fldV QIn xG fET (fun z => (fET z).length) (cf_mono _ _ xG cf_xG (fun _ _ => True.intro))
    (cf_mono _ _ fET cf_fET (fun _ _ => True.intro)) qin_fst .x (fun z _ => xG_le z)

/-- **the threshold reader is a program.** -/
theorem cf_hR : CompF QIn (fun z => tr (hR z)) :=
  cf_comp QIn (fun _ => True) (fun z => fET (sET (sET (sET (sET (fET (sET (sET z)))))))) (fun w => tr w.length)
    (cf_mono _ _ _ (cf_c _ fET (cf_c _ sET (cf_c _ sET (cf_c _ sET (cf_c _ sET (cf_c _ fET (cf_c sET sET cf_sET cf_sET) cf_fET)
      cf_sET) cf_sET) cf_sET) cf_sET) cf_fET) (fun _ _ => True.intro))
    (Found.Owf222.cf_len _) (fun _ _ => True.intro)

/-- a context carrying the threshold hh and the coded seed table gs. -/
def ctxG (hh : Nat) (gs : List (List Bool)) (rest : List Bool) : List Bool := enc (tr hh) (enc (cList (fun x => x) gs) rest)

section
variable (m n L l hh : Nat) (gs : List (List Bool)) (rest y T : List Bool) (ps : List (List Bool))

theorem xG_val : xG (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))) ps)) =
    cList (fun x => x) gs := by
  unfold xG stQ ctxG
  rw [sET_enc, sET_enc, fET_enc, sET_enc, sET_enc, sET_enc, sET_enc, sET_enc, fET_enc]

theorem gR_val (hm : m < gs.length) :
    gR (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))) ps)) =
      selS gs m := by
  unfold gR
  rw [xG_val, fET_enc, tr_len]
  exact sEk_sel m gs hm

theorem hR_val :
    hR (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))) ps)) = hh := by
  unfold hR stQ ctxG
  rw [sET_enc, sET_enc, fET_enc, sET_enc, sET_enc, sET_enc, sET_enc, fET_enc, tr_len]

end

end Found.Pnp3160

#print axioms Found.Pnp3160.sEk_sel
#print axioms Found.Pnp3160.cf_xG
#print axioms Found.Pnp3160.xG_le
#print axioms Found.Pnp3160.qin_fst
#print axioms Found.Pnp3160.cf_gR
#print axioms Found.Pnp3160.cf_hR
#print axioms Found.Pnp3160.xG_val
#print axioms Found.Pnp3160.gR_val
#print axioms Found.Pnp3160.hR_val
