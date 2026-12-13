/-
  T330 piece 1077. found/Pnp1077 -- the Karp--Lipton collapse for register machines (route (a)-3:
  if every NP_RM language has circuits of size pe e n at each length n, then every Sigma_3
  language is a Sigma_2 language. From the Sigma_3 form of Pnp1059 the inner "for all y2 exists
  y3" is padded to fixed lengths (Pnp1065) and read from one string (Vu of Pnp1068); a circuit for
  the extension language of Vu (Pnp1047) at the length of the prefix walk is guessed together with
  y1, and the check WK of Pnp1071 runs its greedy walk (Pnp1053, Pnp1074); every guessed string
  gives a walk, so a false guess cannot make the check true).

  Wp, Mp, bY, cW: the length bounds. len_w, len_Y, len_q: the length facts. kl_sig3: the collapse.
    * and_r, or_r, beq_self, Wp, Mp, bY, cW, pe_Mp, len_w, len_Y, len_q, kl_sig3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1074
import found.Pnp1065
import found.Pnp1059
import found.Pnp1053
import found.Pnp1047

namespace Found.Pnp1077

open Found.Pnp3 (PE pe pe_mono pe_comp comp)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf4 (InPrm InNPrm)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp965 (sET sET_enc)
open Found.Pnp914 (SigK)
open Found.Pnp1035 (gr)
open Found.Pnp1044 (ExtL)
open Found.Pnp1049 (cD cD_enc gr_congr)
open Found.Pnp1065 (S3 Vin inner_pad ble_t and_t)
open Found.Pnp1068 (Vu vu_val inP_vu)
open Found.Pnp1071 (WK inP_wk)
open Found.Pnp1074 (wk_val)

theorem and_r (a b : Bool) (h : (a && b) = true) : b = true := (and_t a b h).2

theorem or_r (a b : Bool) (h : ((!a) || b) = true) (ha : a = true) : b = true := by
  rw [ha] at h
  exact h

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

def Wp (b1 : PE) : PE := .add (.add (.add .x .x) (.c 2)) b1
def Mp (b2 b3 : PE) : PE :=
  .add (.add (.add (.add (.add .x .x) (.c 2)) (.add b2 (.c 1))) (.add (comp b3 (.add (.add (.add .x .x) (.c 2)) b2)) (.c 1)))
    (.c 1)
def bY (e b1 b2 b3 : PE) : PE := .add (.add (.add b1 b1) (.c 2)) (comp (comp e (Mp b2 b3)) (Wp b1))
def cW (b2 : PE) : PE := .add b2 (.c 1)

theorem pe_Mp (b2 b3 : PE) (w : List Bool) :
    pe (Mp b2 b3) w.length = w.length + w.length + 2 + (pe b2 w.length + 1) + (S3 b2 b3 w + 1) + 1 := by
  show w.length + w.length + 2 + (pe b2 w.length + 1) + (pe (comp b3 _) w.length + 1) + 1 = _
  rw [pe_comp]
  rfl

theorem len_w (b1 : PE) (x y1 : List Bool) (hy : y1.length <= pe b1 x.length) :
    (enc x y1).length <= pe (Wp b1) x.length := by
  rw [Found.Owf140.enc_len]
  exact Nat.add_le_add_left hy _

theorem len_Y (e b1 b2 b3 : PE) (x y1 d : List Bool) (hy : y1.length <= pe b1 x.length)
    (hd : d.length <= pe e (pe (Mp b2 b3) (enc x y1).length)) :
    (enc y1 d).length <= pe (bY e b1 b2 b3) x.length := by
  rw [Found.Owf140.enc_len]
  show _ <= pe b1 x.length + pe b1 x.length + 2 + pe (comp (comp e (Mp b2 b3)) (Wp b1)) x.length
  rw [pe_comp, pe_comp]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hy hy) 2)
    (Nat.le_trans hd (pe_mono _ _ (pe_mono _ _ (len_w b1 x y1 hy) _) e))

theorem len_q (b2 : PE) (x Y : List Bool) (q : List Bool) (hq : q.length = pe b2 (enc x (fET Y)).length + 1) :
    q.length <= pe (cW b2) (enc x Y).length := by
  rw [hq]
  show _ <= pe b2 (enc x Y).length + 1
  refine Nat.add_le_add_right (pe_mono _ _ ?_ b2) 1
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len]
  exact Nat.add_le_add_left (Found.Pnp1013.fET_le Y) _

theorem kl_sig3 (e : PE) (hS : forall L, InNPrm L -> Found.Pnp1038.SmallE e L) (L : List Bool -> Bool)
    (h : SigK 3 L) : SigK 2 L := by
  obtain ⟨V3, b1, b2, b3, hV3, hL⟩ := Found.Pnp1059.sig3_elim L h
  have hVu : InPrm (Vu V3 b2 b3) := inP_vu V3 hV3 b2 b3
  refine Found.Pnp1059.sig2_intro (WK V3 b1 b2 b3) (inP_wk V3 hV3 b1 b2 b3) (bY e b1 b2 b3) (cW b2) L
    (fun x => (hL x).trans ⟨fun ⟨y1, hy1, hall⟩ => ?_, fun ⟨Y, _, hall⟩ => ?_⟩)
  · have hin := (inner_pad V3 b2 b3 (enc x y1)).1 hall
    obtain ⟨C, o, hl, hc⟩ := hS (ExtL (Vu V3 b2 b3)) (Found.Pnp1047.ext_np _ hVu)
      (pe (Mp b2 b3) (enc x y1).length)
    rw [pe_Mp] at hc
    refine ⟨enc y1 (Found.Pnp760.encD C o), len_Y e b1 b2 b3 x y1 _ hy1 hl, fun q _ => ?_⟩
    rw [wk_val, fET_enc, sET_enc, ble_t _ _ hy1]
    show ((!(Nat.beq q.length (pe b2 (enc x y1).length + 1))) || _) = true
    cases hb : Nat.beq q.length (pe b2 (enc x y1).length + 1) with
    | false => rfl
    | true =>
      have hq : q.length = pe b2 (enc x y1).length + 1 := Nat.eq_of_beq_eq_true hb
      obtain ⟨z, hz, hv⟩ := hin q hq
      have hm : (enc (enc x y1) q).length =
          (enc x y1).length + (enc x y1).length + 2 + (pe b2 (enc x y1).length + 1) := by
        rw [Found.Owf140.enc_len, hq]
      have hk := (Found.Pnp1053.kl_pre (Vu V3 b2 b3) C o _ (S3 b2 b3 (enc x y1) + 1) hc (enc (enc x y1) q) hm).1
        ⟨z, hz, by rw [vu_val V3 b2 b3 _ q z hq]; exact hv⟩
      rw [gr_congr _ _ (fun r p => cD_enc C o r p)]
      exact hk
  · have hw0 := hall [] (Nat.zero_le _)
    rw [wk_val] at hw0
    refine ⟨fET Y, Nat.le_of_ble_eq_true (and_t _ _ hw0).1, (inner_pad V3 b2 b3 (enc x (fET Y))).2 (fun q2 hq2 => ?_)⟩
    have hw := hall q2 (len_q b2 x Y q2 hq2)
    rw [wk_val] at hw
    have hv := or_r _ _ (and_r _ _ hw) (by rw [hq2]; exact beq_self _)
    obtain ⟨z, hz, hg⟩ := Found.Pnp1053.gr_pre (cD (sET Y)) (S3 b2 b3 (enc x (fET Y)) + 1) (enc (enc x (fET Y)) q2)
    rw [hg, vu_val V3 b2 b3 _ q2 z hq2] at hv
    exact ⟨z, hz, hv⟩

end Found.Pnp1077

#print axioms Found.Pnp1077.and_r
#print axioms Found.Pnp1077.beq_self
#print axioms Found.Pnp1077.or_r
#print axioms Found.Pnp1077.pe_Mp
#print axioms Found.Pnp1077.len_w
#print axioms Found.Pnp1077.len_Y
#print axioms Found.Pnp1077.len_q
#print axioms Found.Pnp1077.kl_sig3
