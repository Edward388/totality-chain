/-
  T330 piece 1099. found/Pnp1099 -- two existential quantifiers merge into one at every level
  (route (a)-3: if N is at level k + 1 and L x holds iff some y of length at most pe b |x| has
  N (enc x y), then L is at level k + 1: the witness y and the inner witness z of N are guessed as
  one string u = enc y z; the new check reads x, y, z back with fET and sET, tests the two length
  bounds by computation and runs the old check on enc (enc x y) z; closure of SigK k under such
  selections is Pnp1086).

  yQ, zQ, gQ, okQ, bQ, aQ, cQ: the decoding, the length test and the bounds. key_ok, key_back:
  Boolean facts. cf_yQ, cf_zQ, cf_gQ, bf_okQ, len_gQ, yQ_enc, zQ_enc, gQ_enc: computability, size
  and decoding. sig_proj: the merge.
    * yQ, zQ, gQ, okQ, bQ, aQ, cQ, key_ok, key_back, cf_yQ, cf_zQ, cf_gQ, bf_okQ, len_gQ, yQ_enc,
      zQ_enc, gQ_enc, sig_proj.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1089

namespace Found.Pnp1099

open Found.Pnp3 (PE pe pe_mono pe_comp comp)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp914 (SigK)
open Found.Pnp267 (T)
open Found.Pnp1077 (Wp len_w)
open Found.Owf219 (CompF cf_comp)
open Found.Pnp1010 (BF)

def yQ (t : List Bool) : List Bool := fET (sET t)
def zQ (t : List Bool) : List Bool := sET (sET t)
def gQ (t : List Bool) : List Bool := enc (enc (fET t) (yQ t)) (zQ t)
def okQ (b c : PE) (t : List Bool) : Bool :=
  Nat.ble (yQ t).length (pe b (fET t).length) && Nat.ble (zQ t).length (pe c (enc (fET t) (yQ t)).length)
def bQ (b c : PE) : PE := .add (.add (.add b b) (.c 2)) (comp c (Wp b))

theorem key_ok (o v : Bool) (h : (!(((!o) || v) && true)) = true) : o = true /\ (!v) = true := by
  cases o with
  | false => cases h
  | true => cases v with
    | false => exact ⟨rfl, rfl⟩
    | true => cases h

theorem key_back (o v : Bool) (ho : o = true) (hv : (!v) = true) : (!(((!o) || v) && true)) = true := by
  rw [ho]
  cases v with
  | false => rfl
  | true => cases hv

theorem cf_yQ : CompF T yQ := cf_comp T T sET fET cf_sET cf_fET (fun _ _ => True.intro)

theorem cf_zQ : CompF T zQ := cf_comp T T sET sET cf_sET cf_sET (fun _ _ => True.intro)

theorem cf_gQ : CompF T gQ :=
  Found.Owf274.cf_cons2 T _ _ (Found.Owf274.cf_cons2 T _ _ cf_fET cf_yQ) cf_zQ

theorem bf_okQ (b c : PE) : BF T (okQ b c) :=
  Found.Pnp1010.bf_and T _ _
    (Found.Pnp1010.bf_ble T _ _ (Found.Pnp1057.cf_len yQ cf_yQ) (Found.Pnp267.cf_lenpe b fET cf_fET))
    (Found.Pnp1010.bf_ble T _ _ (Found.Pnp1057.cf_len zQ cf_zQ)
      (Found.Pnp267.cf_lenpe c _ (Found.Owf274.cf_cons2 T _ _ cf_fET cf_yQ)))

def aQ : PE := .add (.add (.add .x .x) (.c 2)) .x
def cQ : PE := .add (.add (.add aQ aQ) (.c 2)) .x

theorem len_gQ (t : List Bool) : (gQ t).length <= pe cQ t.length := by
  have a := Found.Pnp1013.fET_le t
  have b : (yQ t).length <= t.length := Nat.le_trans (Found.Pnp1013.fET_le _) (Found.Pnp1013.sET_le t)
  have c : (zQ t).length <= t.length := Nat.le_trans (Found.Pnp1013.sET_le _) (Found.Pnp1013.sET_le t)
  have e1 : (enc (fET t) (yQ t)).length <= t.length + t.length + 2 + t.length := by
    rw [Found.Owf140.enc_len]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add a a) 2) b
  show (enc (enc (fET t) (yQ t)) (zQ t)).length <=
    (t.length + t.length + 2 + t.length) + (t.length + t.length + 2 + t.length) + 2 + t.length
  rw [Found.Owf140.enc_len]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add e1 e1) 2) c

theorem yQ_enc (x y z : List Bool) : yQ (enc x (enc y z)) = y := by
  show fET (sET (enc x (enc y z))) = y
  rw [sET_enc, fET_enc]

theorem zQ_enc (x y z : List Bool) : zQ (enc x (enc y z)) = z := by
  show sET (sET (enc x (enc y z))) = z
  rw [sET_enc, sET_enc]

theorem gQ_enc (x u : List Bool) : gQ (enc x u) = enc (enc x (fET u)) (sET u) := by
  show enc (enc (fET (enc x u)) (fET (sET (enc x u)))) (sET (sET (enc x u))) = _
  rw [fET_enc, sET_enc]

/-- Two bounded existential quantifiers over a level k + 1 language merge into one. -/
theorem sig_proj (k : Nat) (N : List Bool -> Bool) (hN : SigK (k + 1) N) (b : PE) (L : List Bool -> Bool)
    (h : forall x, L x = true <-> Exists fun y : List Bool => y.length <= pe b x.length /\ N (enc x y) = true) :
    SigK (k + 1) L :=
  match hN with
  | ⟨V, c, hV, hNV⟩ =>
    ⟨fun t => ((!(okQ b c t)) || V (gQ t)) && true, bQ b c,
      Found.Pnp1086.sigK_sel k V hV gQ cQ (fun t => !(okQ b c t)) (fun _ => true) cf_gQ len_gQ
        (Found.Pnp1010.bf_not T _ (bf_okQ b c)) (Found.Pnp271.cf_const T [true]),
      fun x => (h x).trans ⟨fun ⟨y, hy, hn⟩ => by
          obtain ⟨z, hz, hv⟩ := (hNV (enc x y)).1 hn
          refine ⟨enc y z, ?_, ?_⟩
          · rw [Found.Owf140.enc_len]
            show _ <= pe b x.length + pe b x.length + 2 + pe (comp c (Wp b)) x.length
            rw [pe_comp]
            exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hy hy) 2)
              (Nat.le_trans hz (pe_mono _ _ (len_w b x y hy) c))
          · refine key_back _ _ ?_ ?_
            · show (Nat.ble (yQ (enc x (enc y z))).length (pe b (fET (enc x (enc y z))).length) &&
                Nat.ble (zQ (enc x (enc y z))).length (pe c (enc (fET (enc x (enc y z))) (yQ (enc x (enc y z)))).length)) = true
              rw [yQ_enc, zQ_enc, fET_enc, Found.Pnp1065.ble_t _ _ hy, Found.Pnp1065.ble_t _ _ hz]
              rfl
            · rw [gQ_enc, fET_enc, sET_enc]
              exact hv,
        fun ⟨u, _, hv⟩ => by
          obtain ⟨ho, hv'⟩ := key_ok _ _ hv
          have hp := Found.Pnp1065.and_t _ _ ho
          have h1 : Nat.ble (yQ (enc x u)).length (pe b (fET (enc x u)).length) = true := hp.1
          have h2 : Nat.ble (zQ (enc x u)).length (pe c (enc (fET (enc x u)) (yQ (enc x u))).length) = true := hp.2
          have ey : yQ (enc x u) = fET u := by
            show fET (sET (enc x u)) = fET u
            rw [sET_enc]
          have ez : zQ (enc x u) = sET u := by
            show sET (sET (enc x u)) = sET u
            rw [sET_enc]
          rw [ey, fET_enc] at h1
          rw [ez, ey, fET_enc] at h2
          rw [gQ_enc] at hv'
          exact ⟨fET u, Nat.le_of_ble_eq_true h1, (hNV _).2 ⟨sET u, Nat.le_of_ble_eq_true h2, hv'⟩⟩⟩⟩

end Found.Pnp1099

#print axioms Found.Pnp1099.key_ok
#print axioms Found.Pnp1099.key_back
#print axioms Found.Pnp1099.cf_yQ
#print axioms Found.Pnp1099.cf_zQ
#print axioms Found.Pnp1099.cf_gQ
#print axioms Found.Pnp1099.bf_okQ
#print axioms Found.Pnp1099.len_gQ
#print axioms Found.Pnp1099.yQ_enc
#print axioms Found.Pnp1099.zQ_enc
#print axioms Found.Pnp1099.gQ_enc
#print axioms Found.Pnp1099.sig_proj
