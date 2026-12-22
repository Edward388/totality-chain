/-
  T330 piece 2432. found/Pnp2432 -- record faithfulness of the universal verifier (cell 3, step (S0')).

  Let D be a verifier with time and witness bound pw a c (k + 1) for V (the run part of InNPs), H = hP a (k + 1) c D its
  bounded-witness wrapper (Pnp2429), and z an input whose header c0 codes H (takeR z = some c0, codeR c0 = some (H, r)).
  faith: if |z| >= KR a c k * 3^(k+1), then some w' with |w'| <= |z|^(k+2) makes uR (k + 1) z w' true exactly when some
  w with |w| <= pw a c (k + 1) |z ++ [true]| makes V (enc (z ++ [true]) w) true. Forward: an accepted record is a
  run of H (Pnp2371.vOut_iff, Pnp2302.rec_out) and H rejects long witnesses (Pnp2430.h_long). Backward: the true
  record of the run of H (Pnp2302.rec_complete, Pnp2430.h_short) fits the bound (Pnp2431.rec_bound, thr).
    * uR_eq, h_out, faith.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2431
import lib.Semi

namespace Found.Pnp2432

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg)
open Found.Pnp21 (Runs)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR)
open Found.Pnp68 (Inside)
open Found.Pnp2337 (pw)
open Found.Pnp2400 (uR)
open Found.Pnp2429 (hP)
open Found.Pnp2431 (KR rec_bound thr)

theorem uR_eq (k : Nat) (z w' c0 r : List Bool) (p : List Ins) (hb : Nat.ble w'.length (1 * z.length ^ (k + 1)) = true)
    (ht : Found.Pnp2394.takeR z = some c0) (hc : Found.Pnp2387.codeR c0 = some (p, r)) :
    uR k z w' = Found.Pnp2370.vOut p (enc (z ++ [true]) (Found.Pnp2376.splitE w').1)
      (Found.Pnp2372.nrm (Found.Pnp2376.splitE w').2) := by
  show (match Nat.ble w'.length (1 * z.length ^ (k + 1)) with
    | false => false
    | true => match Found.Pnp2394.takeR z with
      | none => false
      | some c => match Found.Pnp2387.codeR c with
        | none => false
        | some (p, _) => Found.Pnp2370.vOut p (enc (z ++ [true]) (Found.Pnp2376.splitE w').1)
            (Found.Pnp2372.nrm (Found.Pnp2376.splitE w').2)) = _
  rw [hb, ht]
  show (match Found.Pnp2387.codeR c0 with
    | none => false
    | some (p, _) => Found.Pnp2370.vOut p (enc (z ++ [true]) (Found.Pnp2376.splitE w').1)
        (Found.Pnp2372.nrm (Found.Pnp2376.splitE w').2)) = _
  rw [hc]

theorem h_out (k a c : Nat) (V : List Bool -> Bool) (D : List Ins)
    (hD : forall x w, w.length <= pw a c (k + 1) x.length -> Exists fun N => Exists fun y => N <= pw a c (k + 1) x.length /\
      Runs D N 0 (inpR (enc x w)) D.length y /\ Inside D N (Cfg.mk 0 (inpR (enc x w))) /\
      Found.Owf4.outBit (y 16) = V (enc x w)) (x w : List Bool) :
    Exists fun M => Exists fun y => Runs (hP a (k + 1) c D) M 0 (inpR (enc x w)) (hP a (k + 1) c D).length y /\
      (w.length <= pw a c (k + 1) x.length -> Found.Owf4.outBit (y 16) = V (enc x w) /\
        M <= 10 * (enc x w).length + 3 + Found.Pnp2428.wqB a (k + 1) c x.length w.length + 1 + pw a c (k + 1) x.length) /\
      (Nat.ble w.length (pw a c (k + 1) x.length) = false -> Found.Owf4.outBit (y 16) = false) := by
  cases hb : Nat.ble w.length (a * x.length ^ (k + 1) + c) with
  | true =>
    obtain ⟨N, yD, bN, hr, hin, ho⟩ := hD x w (Found.Pnp2367.ble_le _ _ hb)
    obtain ⟨M, y, bM, R, y16⟩ := Found.Pnp2430.h_short a (k + 1) c D x w hb N yD hr hin
    refine ⟨M, y, R, fun _ => ⟨by rw [y16]; exact ho, Nat.le_trans bM (Nat.add_le_add_left bN _)⟩, fun h => ?_⟩
    have h' : Nat.ble w.length (a * x.length ^ (k + 1) + c) = false := h
    rw [hb] at h'
    cases h'
  | false =>
    obtain ⟨M, y, _, R, y16⟩ := Found.Pnp2430.h_long a (k + 1) c D x w hb
    refine ⟨M, y, R, fun h => ?_, fun _ => by rw [y16]; rfl⟩
    have h' := Found.Pnp2404.le_ble _ _ h
    have h'' : Nat.ble w.length (a * x.length ^ (k + 1) + c) = true := h'
    rw [hb] at h''
    cases h''

theorem faith (k a c : Nat) (V : List Bool -> Bool) (D : List Ins)
    (hD : forall x w, w.length <= pw a c (k + 1) x.length -> Exists fun N => Exists fun y => N <= pw a c (k + 1) x.length /\
      Runs D N 0 (inpR (enc x w)) D.length y /\ Inside D N (Cfg.mk 0 (inpR (enc x w))) /\
      Found.Owf4.outBit (y 16) = V (enc x w))
    (z c0 r : List Bool) (ht : Found.Pnp2394.takeR z = some c0)
    (hc : Found.Pnp2387.codeR c0 = some (hP a (k + 1) c D, r)) (hz : KR a c k * 3 ^ (k + 1) <= z.length)
    (h1 : 1 <= z.length) :
    (Exists fun w' : List Bool => w'.length <= 1 * z.length ^ (k + 1 + 1) /\ uR (k + 1) z w' = true) <->
      (Exists fun w : List Bool => w.length <= pw a c (k + 1) (z ++ [true]).length /\ V (enc (z ++ [true]) w) = true) := by
  constructor
  · intro ⟨w', hl, hu⟩
    rw [uR_eq (k + 1) z w' c0 r _ (Found.Pnp2404.le_ble _ _ hl) ht hc] at hu
    obtain ⟨rok, rout⟩ := Found.Pnp2371.vOut_true _ _ _ hu
    obtain ⟨M, y, R, hs, hlg⟩ := h_out k a c V D hD (z ++ [true]) (Found.Pnp2376.splitE w').1
    have e := Found.Pnp2302.rec_out _ _ M y _ R rok
    rw [rout] at e
    cases hb : Nat.ble (Found.Pnp2376.splitE w').1.length (pw a c (k + 1) (z ++ [true]).length) with
    | false =>
      rw [hlg hb] at e
      cases e
    | true =>
      have hw := Found.Pnp2367.ble_le _ _ hb
      refine ⟨_, hw, ?_⟩
      rw [← (hs hw).1]
      exact e.symm
  · intro ⟨w, hw, hv⟩
    obtain ⟨M, y, R, hs, _⟩ := h_out k a c V D hD (z ++ [true]) w
    obtain ⟨ho, bM⟩ := hs hw
    obtain ⟨rok, rlen, _⟩ := Found.Pnp2302.rec_complete _ _ M y R
    have rout := Found.Pnp2302.rec_out _ _ M y _ R rok
    rw [ho, hv] at rout
    have vo := Found.Pnp2371.true_vOut _ _ _ rok rout
    have hlen : (enc w (Found.Pnp2338.rcode (Found.Pnp2301.trueTr (hP a (k + 1) c D) M
        (Cfg.mk 0 (inpR (enc (z ++ [true]) w)))))).length <= 1 * z.length ^ (k + 1 + 1) := by
      rw [Found.Pnp2417.len_enc]
      have lr := Found.Pnp2338.len_rcode_le (Found.Pnp2301.trueTr (hP a (k + 1) c D) M (Cfg.mk 0 (inpR (enc (z ++ [true]) w))))
      rw [rlen] at lr
      have ly : (z ++ [true]).length = z.length + 1 := by
        rw [Found.Pnp2398.len_appG]
        rfl
      rw [Found.Pnp2417.len_enc, ly] at bM
      rw [ly] at hw
      have RB := rec_bound a c k (z.length + 1) w.length M hw bM
      have TH := thr (KR a c k) k z.length hz h1
      refine Nat.le_trans ?_ (Nat.le_trans RB TH)
      have e : 2 * w.length + 2 * M + 2 = 2 * w.length + (M + M + 1 + 1) := by lib_nat
      rw [e]
      exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right lr 1) 1) _
    refine ⟨_, hlen, ?_⟩
    rw [uR_eq (k + 1) z _ c0 r _ (Found.Pnp2404.le_ble _ _ hlen) ht hc, Found.Pnp2376.splitE_enc,
      Found.Pnp2372.nrm_rcode]
    exact vo

end Found.Pnp2432

#print axioms Found.Pnp2432.uR_eq
#print axioms Found.Pnp2432.h_out
#print axioms Found.Pnp2432.faith
