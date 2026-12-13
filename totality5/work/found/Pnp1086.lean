/-
  T330 piece 1086. found/Pnp1086 -- the levels SigK k are closed under selection by P_RM tests
  through a computed shrinking map (route (a)-3, a tool for the Pi side of the hierarchy: if L is
  in SigK k, g is computed with |g u| <= |u|, and a, b are one-bit tests computed in polynomial
  time, then u |-> (a u || L (g u)) && b u is in SigK k (|g u| <= pe cg |u| is enough). By induction on k: at level 0 it is a
  computed test; at level k + 1, with L x iff some y of length at most pe b0 |x| makes V false,
  the same y works for the selected language, the length condition on y moves inside the inner
  test, and the inner test has the same selected form over the map t |-> enc (g (fET t)) (sET t)).

  gP, okP, AP, BP, cgP: the inner map, the length test, the two inner tests, the inner length
  bound. sigK_congr: SigK k respects pointwise equality. sigK_sel: the closure. sigK_fET: SigK k is
  closed under reading the first component.
    * sel_fwd, and_f, gP, okP, AP, BP, cgP, gP_val, okP_val, AP_val, BP_val, len_gP, sigK_congr,
      sigK_sel, sigK_fET.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1080

namespace Found.Pnp1086

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Owf4 (InPrm)
open Found.Owf219 (CompF cf_comp)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp914 (SigK)
open Found.Pnp1010 (BF bf_and bf_or bf_not bf_ble)
open Found.Pnp267 (T)

theorem sel_fwd (a l b : Bool) (h : ((a || l) && b) = true) : b = true /\ (a = true \/ (a = false /\ l = true)) := by
  cases b with
  | false => cases a <;> cases l <;> exact Bool.noConfusion h
  | true => cases a with
    | true => exact ⟨rfl, Or.inl rfl⟩
    | false => cases l with
      | false => exact Bool.noConfusion h
      | true => exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem and_f (x : Bool) : (x && false) = false := by cases x <;> rfl

def gP (g : List Bool -> List Bool) (t : List Bool) : List Bool := enc (g (fET t)) (sET t)
def okP (b0 : PE) (g : List Bool -> List Bool) (t : List Bool) : Bool :=
  Nat.ble (sET t).length (pe b0 (g (fET t)).length)
def AP (b : List Bool -> Bool) (b0 : PE) (g : List Bool -> List Bool) (t : List Bool) : Bool :=
  !(b (fET t)) || !(okP b0 g t)
def BP (a b : List Bool -> Bool) (t : List Bool) : Bool := !(b (fET t)) || !(a (fET t))
def cgP (cg : PE) : PE := .add (.add (.add cg cg) (.c 2)) .x

theorem gP_val (g : List Bool -> List Bool) (u y : List Bool) : gP g (enc u y) = enc (g u) y := by
  show enc (g (fET (enc u y))) (sET (enc u y)) = _
  rw [fET_enc, sET_enc]

theorem okP_val (b0 : PE) (g : List Bool -> List Bool) (u y : List Bool) :
    okP b0 g (enc u y) = Nat.ble y.length (pe b0 (g u).length) := by
  show Nat.ble (sET (enc u y)).length (pe b0 (g (fET (enc u y))).length) = _
  rw [fET_enc, sET_enc]

theorem AP_val (b : List Bool -> Bool) (b0 : PE) (g : List Bool -> List Bool) (u y : List Bool) :
    AP b b0 g (enc u y) = (!(b u) || !(Nat.ble y.length (pe b0 (g u).length))) := by
  show (!(b (fET (enc u y))) || !(okP b0 g (enc u y))) = _
  rw [fET_enc, okP_val]

theorem BP_val (a b : List Bool -> Bool) (u y : List Bool) : BP a b (enc u y) = (!(b u) || !(a u)) := by
  show (!(b (fET (enc u y))) || !(a (fET (enc u y)))) = _
  rw [fET_enc]

theorem len_gP (g : List Bool -> List Bool) (cg : PE) (lg : forall u, (g u).length <= pe cg u.length) (t : List Bool) :
    (gP g t).length <= pe (cgP cg) t.length := by
  show (enc (g (fET t)) (sET t)).length <= pe cg t.length + pe cg t.length + 2 + t.length
  rw [Found.Owf140.enc_len]
  have h1 : (g (fET t)).length <= pe cg t.length :=
    Nat.le_trans (lg (fET t)) (pe_mono _ _ (Found.Pnp1013.fET_le t) cg)
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h1 h1) 2) (Found.Pnp1013.sET_le t)

theorem sigK_congr : forall (k : Nat) (L L' : List Bool -> Bool), SigK k L -> (forall x, L x = L' x) -> SigK k L'
  | 0, L, L', h, he => Found.Pnp761.inP_congr L L' h he
  | k + 1, L, L', ⟨V, b, hV, hL⟩, he => ⟨V, b, hV, fun x => by rw [← he x]; exact hL x⟩

theorem sigK_sel : forall (k : Nat) (L : List Bool -> Bool), SigK k L ->
    forall (g : List Bool -> List Bool) (cg : PE) (a b : List Bool -> Bool), CompF T g ->
      (forall u, (g u).length <= pe cg u.length) ->
      BF T a -> BF T b -> SigK k (fun u => (a u || L (g u)) && b u)
  | 0, L, ⟨D, e, hD⟩, g, _, a, b, cg, _, ca, cb =>
    Found.Pnp1062.inP_bf _ (bf_and T _ _ (bf_or T _ _ ca (Found.Pnp1062.bf_dec L D e hD g cg)) cb)
  | k + 1, L, ⟨V, b0, hV, hL⟩, g, cgB, a, b, cg, lg, ca, cb => by
    have cfg : CompF T (fun t => g (fET t)) := cf_comp T T fET g cf_fET cg (fun _ _ => True.intro)
    have cg' : CompF T (gP g) := Found.Owf274.cf_cons2 T _ _ cfg cf_sET
    have cbF : BF T (fun t => b (fET t)) := cf_comp T T fET (fun u => [b u]) cf_fET cb (fun _ _ => True.intro)
    have caF : BF T (fun t => a (fET t)) := cf_comp T T fET (fun u => [a u]) cf_fET ca (fun _ _ => True.intro)
    have cok : BF T (okP b0 g) := bf_ble T (fun t => (sET t).length) (fun t => pe b0 (g (fET t)).length)
      (Found.Pnp1057.cf_len _ cf_sET) (Found.Pnp267.cf_lenpe b0 _ cfg)
    have cA : BF T (AP b b0 g) := bf_or T _ _ (bf_not T _ cbF) (bf_not T _ cok)
    have cB : BF T (BP a b) := bf_or T _ _ (bf_not T _ cbF) (bf_not T _ caF)
    refine ⟨fun t => (AP b b0 g t || V (gP g t)) && BP a b t, Found.Pnp3.comp b0 cgB,
      sigK_sel k V hV (gP g) (cgP cgB) (AP b b0 g) (BP a b) cg' (len_gP g cgB lg) cA cB, fun u => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain ⟨hb, hc⟩ := sel_fwd _ _ _ h
      cases hc with
      | inl ha =>
        refine ⟨[], Nat.zero_le _, ?_⟩
        show (!((AP b b0 g (enc u []) || V (gP g (enc u []))) && BP a b (enc u []))) = true
        rw [BP_val, hb, ha]
        show (!((AP b b0 g (enc u []) || V (gP g (enc u []))) && false)) = true
        rw [and_f]
        rfl
      | inr hc =>
        obtain ⟨ha, hl⟩ := hc
        obtain ⟨y, hy, hv⟩ := (hL (g u)).1 hl
        refine ⟨y, ?_, ?_⟩
        · rw [Found.Pnp3.pe_comp]
          exact Nat.le_trans hy (pe_mono _ _ (lg u) b0)
        · show (!((AP b b0 g (enc u y) || V (gP g (enc u y))) && BP a b (enc u y))) = true
          rw [AP_val, BP_val, gP_val, hb, ha, Nat.ble_eq_true_of_le hy]
          cases hV' : V (enc (g u) y) with
          | false => rfl
          | true => rw [hV'] at hv; exact Bool.noConfusion hv
    · obtain ⟨y, hy, hv⟩ := h
      have hv' : (!((AP b b0 g (enc u y) || V (gP g (enc u y))) && BP a b (enc u y))) = true := hv
      rw [AP_val, BP_val, gP_val] at hv'
      show ((a u || L (g u)) && b u) = true
      cases hb : b u with
      | false => rw [hb] at hv'; exact Bool.noConfusion hv'
      | true =>
        cases ha : a u with
        | true => rfl
        | false =>
          rw [hb, ha] at hv'
          cases ho : Nat.ble y.length (pe b0 (g u).length) with
          | false => rw [ho] at hv'; exact Bool.noConfusion hv'
          | true =>
            cases hV' : V (enc (g u) y) with
            | true => rw [ho, hV'] at hv'; exact Bool.noConfusion hv'
            | false =>
              have hl : L (g u) = true := (hL (g u)).2 ⟨y, Nat.le_of_ble_eq_true ho, by rw [hV']; rfl⟩
              rw [hl]
              rfl

theorem sigK_fET (k : Nat) (L : List Bool -> Bool) (h : SigK k L) : SigK k (fun u => L (fET u)) :=
  sigK_congr k _ _ (sigK_sel k L h fET .x (fun _ => false) (fun _ => true) cf_fET (Found.Pnp1013.fET_le)
    (Found.Pnp271.cf_const T [false]) (Found.Pnp271.cf_const T [true]))
    (fun u => by show ((false || L (fET u)) && true) = L (fET u); cases L (fET u) <;> rfl)

end Found.Pnp1086

#print axioms Found.Pnp1086.sel_fwd
#print axioms Found.Pnp1086.and_f
#print axioms Found.Pnp1086.gP_val
#print axioms Found.Pnp1086.okP_val
#print axioms Found.Pnp1086.AP_val
#print axioms Found.Pnp1086.BP_val
#print axioms Found.Pnp1086.len_gP
#print axioms Found.Pnp1086.sigK_congr
#print axioms Found.Pnp1086.sigK_sel
#print axioms Found.Pnp1086.sigK_fET
