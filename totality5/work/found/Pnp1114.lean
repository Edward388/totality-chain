/-
  T330 piece 1114. found/Pnp1114 -- every level SigK j is closed under intersection and union
  (route (a)-3, induction on j; level 0 is P_RM, closed by the tests of Pnp1010. At level j + 1,
  with A x <-> exists y, !(VA (enc x y)) and B likewise: the union takes one witness, bounded by
  the sum of the two bounds, and the inner language (VA or the first length test fails) and
  (VB or the second fails), at level j by the induction hypothesis and the selection closure
  Pnp1086.sigK_sel; the intersection takes the pair enc y1 y2 as witness and the inner language
  (VA on enc x y1 or a length test fails) or VB on enc x y2).

  okA, okP, g1, g2: the length tests and the maps. sel_val, or_back, and_back: Boolean facts.
  sig_bool: the closure.
    * okA, okP, g1, g2; bf_okA, bf_okP, cf_g1, cf_g2, len_g, g1_enc, g2_enc, sel_val, or_back,
      and_back, sig_bool.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1111

namespace Found.Pnp1114

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp914 (SigK)
open Found.Pnp267 (T)
open Found.Pnp1010 (BF bf_and bf_or bf_not bf_ble)
open Found.Owf219 (CompF cf_comp)
open Found.Pnp1065 (ble_t and_t)
open Found.Pnp1099 (yQ zQ cf_yQ cf_zQ aQ)

def okA (b : PE) (t : List Bool) : Bool := Nat.ble (sET t).length (pe b (fET t).length)
def okP (b1 b2 : PE) (t : List Bool) : Bool :=
  Nat.ble (yQ t).length (pe b1 (fET t).length) && Nat.ble (zQ t).length (pe b2 (fET t).length)
def g1 (t : List Bool) : List Bool := enc (fET t) (yQ t)
def g2 (t : List Bool) : List Bool := enc (fET t) (zQ t)

theorem bf_okA (b : PE) : BF T (okA b) :=
  bf_ble T _ _ (Found.Pnp1057.cf_len sET cf_sET) (Found.Pnp267.cf_lenpe b fET cf_fET)

theorem bf_okP (b1 b2 : PE) : BF T (okP b1 b2) :=
  bf_and T _ _ (bf_ble T _ _ (Found.Pnp1057.cf_len yQ cf_yQ) (Found.Pnp267.cf_lenpe b1 fET cf_fET))
    (bf_ble T _ _ (Found.Pnp1057.cf_len zQ cf_zQ) (Found.Pnp267.cf_lenpe b2 fET cf_fET))

theorem cf_g1 : CompF T g1 := Found.Owf274.cf_cons2 T _ _ cf_fET cf_yQ
theorem cf_g2 : CompF T g2 := Found.Owf274.cf_cons2 T _ _ cf_fET cf_zQ

theorem len_g (t u : List Bool) (hu : u.length <= t.length) : (enc (fET t) u).length <= pe aQ t.length := by
  have a := Found.Pnp1013.fET_le t
  show (enc (fET t) u).length <= t.length + t.length + 2 + t.length
  rw [Found.Owf140.enc_len]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add a a) 2) hu

theorem g1_enc (x y1 y2 : List Bool) : g1 (enc x (enc y1 y2)) = enc x y1 := by
  show enc (fET (enc x (enc y1 y2))) (fET (sET (enc x (enc y1 y2)))) = _
  rw [fET_enc, sET_enc, fET_enc]

theorem g2_enc (x y1 y2 : List Bool) : g2 (enc x (enc y1 y2)) = enc x y2 := by
  show enc (fET (enc x (enc y1 y2))) (sET (sET (enc x (enc y1 y2)))) = _
  rw [fET_enc, sET_enc, sET_enc]

theorem okA_enc (b : PE) (x y : List Bool) : okA b (enc x y) = Nat.ble y.length (pe b x.length) := by
  show Nat.ble (sET (enc x y)).length (pe b (fET (enc x y)).length) = _
  rw [fET_enc, sET_enc]

theorem okP_enc (b1 b2 : PE) (x u : List Bool) :
    okP b1 b2 (enc x u) = (Nat.ble (fET u).length (pe b1 x.length) && Nat.ble (sET u).length (pe b2 x.length)) := by
  show (Nat.ble (fET (sET (enc x u))).length (pe b1 (fET (enc x u)).length) &&
    Nat.ble (sET (sET (enc x u))).length (pe b2 (fET (enc x u)).length)) = _
  rw [fET_enc, sET_enc]

/-- The selected form (!o || v) && true. -/
theorem sel_val (o v : Bool) : (((!o) || v) && true) = ((!o) || v) := by cases o <;> cases v <;> rfl

theorem or_back (o1 v1 o2 v2 : Bool) (h : (!((((!o1) || v1) && true) && (((!o2) || v2) && true))) = true) :
    (o1 = true /\ (!v1) = true) \/ (o2 = true /\ (!v2) = true) := by
  cases o1 <;> cases v1 <;> cases o2 <;> cases v2 <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ | exact Bool.noConfusion h

theorem or_fwd1 (o1 v1 r : Bool) (ho : o1 = true) (hv : (!v1) = true) :
    (!((((!o1) || v1) && true) && r)) = true := by
  rw [ho]; cases v1 with
  | true => exact Bool.noConfusion hv
  | false => cases r <;> rfl

theorem or_fwd2 (o2 v2 r : Bool) (ho : o2 = true) (hv : (!v2) = true) :
    (!(r && (((!o2) || v2) && true))) = true := by
  rw [ho]; cases v2 with
  | true => exact Bool.noConfusion hv
  | false => cases r <;> rfl

theorem and_back (o v w : Bool) (h : (!((((!o) || v) && true) || w)) = true) :
    o = true /\ (!v) = true /\ (!w) = true := by
  cases o <;> cases v <;> cases w <;> first | exact ⟨rfl, rfl, rfl⟩ | exact Bool.noConfusion h

theorem and_fwd (o v w : Bool) (ho : o = true) (hv : (!v) = true) (hw : (!w) = true) :
    (!((((!o) || v) && true) || w)) = true := by
  rw [ho]; cases v with
  | true => exact Bool.noConfusion hv
  | false => cases w with
    | true => exact Bool.noConfusion hw
    | false => rfl

theorem ble_of (a b : Nat) (h : Nat.ble a b = true) : a <= b := Nat.le_of_ble_eq_true h

def bP (b1 b2 : PE) : PE := .add (.add (.add b1 b1) (.c 2)) b2

theorem sig_bool : forall j : Nat,
    (forall A B : List Bool -> Bool, SigK j A -> SigK j B -> SigK j (fun x => A x && B x)) /\
    (forall A B : List Bool -> Bool, SigK j A -> SigK j B -> SigK j (fun x => A x || B x))
  | 0 => ⟨fun A B hA hB => Found.Pnp1062.inP_bf _ (bf_and T A B (Found.Pnp1111.bf_inP A hA) (Found.Pnp1111.bf_inP B hB)),
      fun A B hA hB => Found.Pnp1062.inP_bf _ (bf_or T A B (Found.Pnp1111.bf_inP A hA) (Found.Pnp1111.bf_inP B hB))⟩
  | j + 1 =>
    have IH := sig_bool j
    have sel : forall V : List Bool -> Bool, SigK j V -> forall b : PE, SigK j (fun t => ((!(okA b t)) || V t) && true) :=
      fun V hV b => Found.Pnp1086.sigK_sel j V hV (fun t => t) .x (fun t => !(okA b t)) (fun _ => true)
        (Found.Owf219.cf_id _) (fun _ => Nat.le_refl _) (bf_not T _ (bf_okA b)) (Found.Pnp271.cf_const T [true])
    ⟨fun A B hA hB => match hA, hB with
      | ⟨VA, b1, hVA, hLA⟩, ⟨VB, b2, hVB, hLB⟩ =>
        ⟨fun t => ((((!(okP b1 b2 t)) || VA (g1 t)) && true) || VB (g2 t)), bP b1 b2,
          IH.2 _ _ (Found.Pnp1086.sigK_sel j VA hVA g1 aQ (fun t => !(okP b1 b2 t)) (fun _ => true) cf_g1
              (fun t => len_g t _ (Nat.le_trans (Found.Pnp1013.fET_le _) (Found.Pnp1013.sET_le t)))
              (bf_not T _ (bf_okP b1 b2)) (Found.Pnp271.cf_const T [true]))
            (Found.Pnp1105.sig_red j VB hVB g2 aQ cf_g2
              (fun t => len_g t _ (Nat.le_trans (Found.Pnp1013.sET_le _) (Found.Pnp1013.sET_le t)))),
          fun x => Iff.intro
            (fun h => match and_t _ _ h with
              | ⟨ha, hb⟩ => match (hLA x).1 ha, (hLB x).1 hb with
                | ⟨y1, h1, v1⟩, ⟨y2, h2, v2⟩ => ⟨enc y1 y2, by
                    rw [Found.Owf140.enc_len]
                    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h1 h1) 2) h2, by
                    show (!((((!(okP b1 b2 (enc x (enc y1 y2)))) || VA (g1 (enc x (enc y1 y2)))) && true) ||
                      VB (g2 (enc x (enc y1 y2))))) = true
                    rw [g1_enc, g2_enc]
                    refine and_fwd _ _ _ ?_ v1 v2
                    rw [okP_enc, fET_enc, sET_enc, ble_t _ _ h1, ble_t _ _ h2]
                    rfl⟩)
            (fun ⟨u, _, hv⟩ => by
              have hv' : (!((((!(okP b1 b2 (enc x u))) || VA (g1 (enc x u))) && true) || VB (g2 (enc x u)))) = true := hv
              obtain ⟨ho, v1, v2⟩ := and_back _ _ _ hv'
              rw [okP_enc] at ho
              obtain ⟨o1, o2⟩ := and_t _ _ ho
              have e1 : g1 (enc x u) = enc x (fET u) := by
                show enc (fET (enc x u)) (fET (sET (enc x u))) = _
                rw [fET_enc, sET_enc]
              have e2 : g2 (enc x u) = enc x (sET u) := by
                show enc (fET (enc x u)) (sET (sET (enc x u))) = _
                rw [fET_enc, sET_enc]
              rw [e1] at v1
              rw [e2] at v2
              show (A x && B x) = true
              rw [(hLA x).2 ⟨fET u, ble_of _ _ o1, v1⟩, (hLB x).2 ⟨sET u, ble_of _ _ o2, v2⟩]
              rfl)⟩,
     fun A B hA hB => match hA, hB with
      | ⟨VA, b1, hVA, hLA⟩, ⟨VB, b2, hVB, hLB⟩ =>
        ⟨fun t => (((!(okA b1 t)) || VA t) && true) && (((!(okA b2 t)) || VB t) && true), .add b1 b2,
          IH.1 _ _ (sel VA hVA b1) (sel VB hVB b2),
          fun x => Iff.intro
            (fun h => by
              cases ea : A x with
              | true =>
                obtain ⟨y, hy, v⟩ := (hLA x).1 ea
                refine ⟨y, Nat.le_trans hy (Nat.le_add_right _ _), ?_⟩
                show (!((((!(okA b1 (enc x y))) || VA (enc x y)) && true) && (((!(okA b2 (enc x y))) || VB (enc x y)) && true))) = true
                exact or_fwd1 _ _ _ (by rw [okA_enc]; exact ble_t _ _ hy) v
              | false =>
                have eb : B x = true := by
                  have h' : (A x || B x) = true := h
                  rw [ea] at h'
                  exact h'
                obtain ⟨y, hy, v⟩ := (hLB x).1 eb
                refine ⟨y, Nat.le_trans hy (Nat.le_add_left _ _), ?_⟩
                show (!((((!(okA b1 (enc x y))) || VA (enc x y)) && true) && (((!(okA b2 (enc x y))) || VB (enc x y)) && true))) = true
                exact or_fwd2 _ _ _ (by rw [okA_enc]; exact ble_t _ _ hy) v)
            (fun ⟨y, _, hv⟩ => by
              show (A x || B x) = true
              cases or_back _ _ _ _ hv with
              | inl a =>
                rw [okA_enc] at a
                rw [(hLA x).2 ⟨y, ble_of _ _ a.1, a.2⟩]
                rfl
              | inr a =>
                rw [okA_enc] at a
                rw [(hLB x).2 ⟨y, ble_of _ _ a.1, a.2⟩]
                cases A x <;> rfl)⟩⟩

end Found.Pnp1114

#print axioms Found.Pnp1114.bf_okA
#print axioms Found.Pnp1114.bf_okP
#print axioms Found.Pnp1114.cf_g1
#print axioms Found.Pnp1114.cf_g2
#print axioms Found.Pnp1114.len_g
#print axioms Found.Pnp1114.g1_enc
#print axioms Found.Pnp1114.g2_enc
#print axioms Found.Pnp1114.okA_enc
#print axioms Found.Pnp1114.okP_enc
#print axioms Found.Pnp1114.sel_val
#print axioms Found.Pnp1114.or_back
#print axioms Found.Pnp1114.or_fwd1
#print axioms Found.Pnp1114.or_fwd2
#print axioms Found.Pnp1114.and_back
#print axioms Found.Pnp1114.and_fwd
#print axioms Found.Pnp1114.ble_of
#print axioms Found.Pnp1114.sig_bool
