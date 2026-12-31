/-
  T330 piece 3253. found/Pnp3253 -- H67 route (i), UniSeed step U1: the prefix language of a seed search.
  For a test G on enc x s and a target length m x, the prefix language preL holds at enc x u when u extends to a
  string s of length m x with G (enc x s). Its verifier preV reads x, u and the extension v from enc (enc x u) v,
  compares |u ++ v| with m x and runs G; it is a BF when G and m are computed (bf_preV). preL is decided by a finite
  search over all strings of length at most m x (upTo, Pnp977), and it is in NP_RM with witness bound B (np_preL).
    * len_app, preV, bf_preV, preL, preV_enc, len_v, preL_iff, np_preL.
  CIC dependence: none.
-/
import found.Pnp3035
import found.Pnp1062
import found.Pnp1010
import found.Owf274
import found.Pnp2181
import found.Owf7
import found.Pnp8
import found.Pnp977
import found.Owf316
import found.Pnp668
namespace Found.Pnp3253
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp267 (T cf_len')
open Found.Pnp1010 (BF bf_and bf_beq)
open Found.Pnp261 (fET cf_fET fET_enc)
open Found.Pnp2181 (sET cf_sET sET_enc)
open Found.Pnp8 (InL allBits allBits_complete allBits_len InL_app_l InL_app_r InL_app_inv)
open Found.Owf7 (anyL anyL_of anyL_true)
open Found.Pnp977 (upTo upTo_mem upTo_len)
open Found.Pnp8 (and_l and_r)

theorem len_app : forall u v : List Bool, (u ++ v).length = u.length + v.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: u, v => (congrArg Nat.succ (len_app u v)).trans (Nat.succ_add _ _).symm

section
variable (G : List Bool -> Bool) (m : List Bool -> Nat)

/-- the verifier: on enc (enc x u) v, |u ++ v| = m x and G (enc x (u ++ v)). -/
def preV (z : List Bool) : Bool :=
  Nat.beq (sET (fET z) ++ sET z).length (m (fET (fET z))) && G (enc (fET (fET z)) (sET (fET z) ++ sET z))

theorem bf_preV (hG : BF T G) (cm : CompF T (fun x => tr (m x))) : BF T (preV G m) := by
  have cX : CompF T (fun z => fET (fET z)) := cf_comp T T fET fET cf_fET cf_fET (fun _ _ => True.intro)
  have cU : CompF T (fun z => sET (fET z)) := cf_comp T T fET sET cf_fET cf_sET (fun _ _ => True.intro)
  have cA : CompF T (fun z => sET (fET z) ++ sET z) := Found.Owf274.cf_app2 T _ _ cU cf_sET
  have cM : CompF T (fun z => tr (m (fET (fET z)))) := cf_comp T T _ (fun x => tr (m x)) cX cm (fun _ _ => True.intro)
  have cE : CompF T (fun z => enc (fET (fET z)) (sET (fET z) ++ sET z)) := Found.Owf274.cf_cons2 T _ _ cX cA
  have cG : BF T (fun z => G (enc (fET (fET z)) (sET (fET z) ++ sET z))) :=
    cf_comp T T _ (fun y => [G y]) cE hG (fun _ _ => True.intro)
  exact bf_and T _ _ (bf_beq T (fun z => (sET (fET z) ++ sET z).length) (fun z => m (fET (fET z))) (cf_len' _ cA) cM) cG

/-- the prefix language: u extends to a string s of length m x with G (enc x s). -/
def preL (w : List Bool) : Bool := anyL (fun v => preV G m (enc w v)) (upTo (m (fET w)))

theorem preV_enc (x u v : List Bool) :
    preV G m (enc (enc x u) v) = (Nat.beq (u ++ v).length (m x) && G (enc x (u ++ v))) := by
  show (Nat.beq (sET (fET (enc (enc x u) v)) ++ sET (enc (enc x u) v)).length (m (fET (fET (enc (enc x u) v)))) &&
    G (enc (fET (fET (enc (enc x u) v))) (sET (fET (enc (enc x u) v)) ++ sET (enc (enc x u) v)))) = _
  rw [fET_enc, fET_enc, sET_enc, sET_enc]

theorem len_v (u v : List Bool) (k : Nat) (h : (u ++ v).length = k) : v.length <= k :=
  h ▸ Nat.le_trans (Nat.le_add_left v.length u.length) (Nat.le_of_eq (len_app u v).symm)

/-- the prefix language holds iff some extension of the right total length passes G. -/
theorem preL_iff (x u : List Bool) :
    preL G m (enc x u) = true <-> Exists fun v : List Bool => (u ++ v).length = m x /\ G (enc x (u ++ v)) = true := by
  have hx : fET (enc x u) = x := fET_enc x u
  constructor
  · intro h
    have ⟨v, _, hv⟩ := anyL_true _ _ h
    rw [preV_enc] at hv
    exact ⟨v, Found.Pnp668.beq_eq _ _ (and_l hv), and_r hv⟩
  · intro ⟨v, hl, hg⟩
    have hin : InL v (upTo (m (fET (enc x u)))) := by
      rw [hx]
      exact upTo_mem _ v (len_v u v _ hl)
    refine anyL_of _ v ?_ _ hin
    rw [preV_enc, hl, Found.Owf316.beq_refl', hg]
    rfl

/-- **the prefix language is in NP_RM.** -/
theorem np_preL (hG : BF T G) (cm : CompF T (fun x => tr (m x))) (B : PE)
    (hm : forall w : List Bool, m (fET w) <= pe B w.length) : Found.Owf4.InNPrm (preL G m) := by
  refine ⟨preV G m, B, Found.Pnp1062.inP_bf _ (bf_preV G m hG cm), fun w => ?_⟩
  constructor
  · intro h
    have ⟨v, hin, hv⟩ := anyL_true _ _ h
    exact ⟨v, Nat.le_trans (upTo_len _ v hin) (hm w), hv⟩
  · intro ⟨v, _, hv⟩
    have hl : (sET (fET (enc w v)) ++ sET (enc w v)).length = m (fET (fET (enc w v))) := Found.Pnp668.beq_eq _ _ (and_l hv)
    rw [fET_enc, sET_enc] at hl
    exact anyL_of _ v hv _ (upTo_mem _ v (len_v _ v _ hl))

end

end Found.Pnp3253

#print axioms Found.Pnp3253.len_app
#print axioms Found.Pnp3253.bf_preV
#print axioms Found.Pnp3253.preV_enc
#print axioms Found.Pnp3253.len_v
#print axioms Found.Pnp3253.preL_iff
#print axioms Found.Pnp3253.np_preL
