/-
  T330 piece 2970. found/Pnp2970 -- cell 3, step C3-7 (s3, TL3a): evaluation laws of VL used by the compiler proof.
  Ev P x e w d says that from some budget on, the big-step semantics evaluates e on x to w in d steps. The laws
  ev_x ... ev_call give the value and the step count of each expression form from those of its parts at one budget,
  and Ev_x ... Ev_call lift them to "from some budget on" by adding the budgets of the parts.
    * Ev, ev_x, ev_nl, ev_cn, ev_hd, ev_tl, ev_ifn0, ev_ifn1, ev_call, Ev_x, Ev_nl, Ev_cn, Ev_hd, Ev_tl, Ev_ifn0, Ev_ifn1,
      Ev_call.
  CIC dependence: none.
-/
import found.Pnp2963
import lib.Semi
namespace Found.Pnp2970
set_option autoImplicit false
open Found.Pnp2963

def Ev (P : List E) (x : V) (e : E) (w : V) (d : Nat) : Prop :=
  Exists fun N : Nat => forall m : Nat, ev P (N + m) x e = some (w, d)

section
variable (P : List E) (x : V) (k : Nat)

theorem ev_x : ev P (k + 1) x .x = some (x, 1) := rfl
theorem ev_nl : ev P (k + 1) x .nl = some (.nil, 1) := rfl

theorem ev_cn (a b : E) (va vb : V) (ca cb : Nat) (ha : ev P (k + 1) x a = some (va, ca))
    (hb : ev P (k + 1) x b = some (vb, cb)) : ev P (k + 1) x (.cn a b) = some (.cons va vb, ca + cb + 2) := by
  have ha' : evx P (fun v e => ev P k v e) x a = some (va, ca) := ha
  have hb' : evx P (fun v e => ev P k v e) x b = some (vb, cb) := hb
  show (match evx P (fun v e => ev P k v e) x a with
    | none => none
    | some (va, ca) => match evx P (fun v e => ev P k v e) x b with
      | none => none
      | some (vb, cb) => some (V.cons va vb, ca + cb + 2)) = _
  rw [ha', hb']

theorem ev_hd (a : E) (va : V) (ca : Nat) (ha : ev P (k + 1) x a = some (va, ca)) :
    ev P (k + 1) x (.hd a) = some (hdV va, ca + 2) := by
  have ha' : evx P (fun v e => ev P k v e) x a = some (va, ca) := ha
  show (match evx P (fun v e => ev P k v e) x a with
    | none => none
    | some (v, c) => some (hdV v, c + 2)) = _
  rw [ha']

theorem ev_tl (a : E) (va : V) (ca : Nat) (ha : ev P (k + 1) x a = some (va, ca)) :
    ev P (k + 1) x (.tl a) = some (tlV va, ca + 2) := by
  have ha' : evx P (fun v e => ev P k v e) x a = some (va, ca) := ha
  show (match evx P (fun v e => ev P k v e) x a with
    | none => none
    | some (v, c) => some (tlV v, c + 2)) = _
  rw [ha']

theorem ev_ifn0 (c t f : E) (cc dt : Nat) (w : V) (hc : ev P (k + 1) x c = some (.nil, cc))
    (ht : ev P (k + 1) x t = some (w, dt)) : ev P (k + 1) x (.ifn c t f) = some (w, cc + 2 + dt) := by
  have hc' : evx P (fun v e => ev P k v e) x c = some (.nil, cc) := hc
  have ht' : evx P (fun v e => ev P k v e) x t = some (w, dt) := ht
  show (match evx P (fun v e => ev P k v e) x c with
    | none => none
    | some (.nil, cc) => addC (cc + 2) (evx P (fun v e => ev P k v e) x t)
    | some (.cons _ _, cc) => addC (cc + 2) (evx P (fun v e => ev P k v e) x f)) = _
  rw [hc', ht']
  rfl

theorem ev_ifn1 (c t f : E) (cc df : Nat) (w p q : V) (hc : ev P (k + 1) x c = some (.cons p q, cc))
    (hf : ev P (k + 1) x f = some (w, df)) : ev P (k + 1) x (.ifn c t f) = some (w, cc + 2 + df) := by
  have hc' : evx P (fun v e => ev P k v e) x c = some (.cons p q, cc) := hc
  have hf' : evx P (fun v e => ev P k v e) x f = some (w, df) := hf
  show (match evx P (fun v e => ev P k v e) x c with
    | none => none
    | some (.nil, cc) => addC (cc + 2) (evx P (fun v e => ev P k v e) x t)
    | some (.cons _ _, cc) => addC (cc + 2) (evx P (fun v e => ev P k v e) x f)) = _
  rw [hc', hf']
  rfl

theorem ev_call (i : Nat) (a : E) (va w : V) (ca d : Nat) (ha : ev P (k + 1) x a = some (va, ca))
    (hb : ev P k va (nthE P i) = some (w, d)) : ev P (k + 1) x (.call i a) = some (w, ca + 2 + d) := by
  have ha' : evx P (fun v e => ev P k v e) x a = some (va, ca) := ha
  show (match evx P (fun v e => ev P k v e) x a with
    | none => none
    | some (v, c) => addC (c + 2) (ev P k v (nthE P i))) = _
  rw [ha']
  show addC (ca + 2) (ev P k va (nthE P i)) = _
  rw [hb]
  rfl

end

theorem e_a (N1 N2 m : Nat) : N1 + N2 + m + 1 = N1 + (N2 + m) + 1 := by lib_nat
theorem e_b (N1 N2 m : Nat) : N1 + N2 + m + 1 = N2 + (N1 + m) + 1 := by lib_nat
theorem e_c (N1 N2 m : Nat) : N1 + N2 + m = N2 + (N1 + m) := by lib_nat

section
variable (P : List E) (x : V)

theorem Ev_x : Ev P x .x x 1 := ⟨1, fun m => by rw [Nat.add_comm]; exact ev_x P x m⟩
theorem Ev_nl : Ev P x .nl .nil 1 := ⟨1, fun m => by rw [Nat.add_comm]; exact ev_nl P x m⟩

theorem Ev_cn (a b : E) (va vb : V) (ca cb : Nat) (ha : Ev P x a va ca) (hb : Ev P x b vb cb) :
    Ev P x (.cn a b) (.cons va vb) (ca + cb + 2) := by
  have ⟨N1, h1⟩ := ha
  have ⟨N2, h2⟩ := hb
  refine ⟨N1 + N2 + 1, fun m => ?_⟩
  rw [show N1 + N2 + 1 + m = N1 + N2 + m + 1 by lib_nat]
  refine ev_cn P x (N1 + N2 + m) a b va vb ca cb ?_ ?_
  · rw [e_a]; exact h1 (N2 + m + 1)
  · rw [e_b]; exact h2 (N1 + m + 1)

theorem Ev_hd (a : E) (va : V) (ca : Nat) (ha : Ev P x a va ca) : Ev P x (.hd a) (hdV va) (ca + 2) := by
  have ⟨N1, h1⟩ := ha
  refine ⟨N1 + 1, fun m => ?_⟩
  rw [show N1 + 1 + m = N1 + m + 1 by lib_nat]
  exact ev_hd P x (N1 + m) a va ca (h1 (m + 1))

theorem Ev_tl (a : E) (va : V) (ca : Nat) (ha : Ev P x a va ca) : Ev P x (.tl a) (tlV va) (ca + 2) := by
  have ⟨N1, h1⟩ := ha
  refine ⟨N1 + 1, fun m => ?_⟩
  rw [show N1 + 1 + m = N1 + m + 1 by lib_nat]
  exact ev_tl P x (N1 + m) a va ca (h1 (m + 1))

theorem Ev_ifn0 (c t f : E) (cc dt : Nat) (w : V) (hc : Ev P x c .nil cc) (ht : Ev P x t w dt) :
    Ev P x (.ifn c t f) w (cc + 2 + dt) := by
  have ⟨N1, h1⟩ := hc
  have ⟨N2, h2⟩ := ht
  refine ⟨N1 + N2 + 1, fun m => ?_⟩
  rw [show N1 + N2 + 1 + m = N1 + N2 + m + 1 by lib_nat]
  refine ev_ifn0 P x (N1 + N2 + m) c t f cc dt w ?_ ?_
  · rw [e_a]; exact h1 (N2 + m + 1)
  · rw [e_b]; exact h2 (N1 + m + 1)

theorem Ev_ifn1 (c t f : E) (cc df : Nat) (w p q : V) (hc : Ev P x c (.cons p q) cc) (hf : Ev P x f w df) :
    Ev P x (.ifn c t f) w (cc + 2 + df) := by
  have ⟨N1, h1⟩ := hc
  have ⟨N2, h2⟩ := hf
  refine ⟨N1 + N2 + 1, fun m => ?_⟩
  rw [show N1 + N2 + 1 + m = N1 + N2 + m + 1 by lib_nat]
  refine ev_ifn1 P x (N1 + N2 + m) c t f cc df w p q ?_ ?_
  · rw [e_a]; exact h1 (N2 + m + 1)
  · rw [e_b]; exact h2 (N1 + m + 1)

theorem Ev_call (i : Nat) (a : E) (va w : V) (ca d : Nat) (ha : Ev P x a va ca) (hb : Ev P va (nthE P i) w d) :
    Ev P x (.call i a) w (ca + 2 + d) := by
  have ⟨N1, h1⟩ := ha
  have ⟨N2, h2⟩ := hb
  refine ⟨N1 + N2 + 1, fun m => ?_⟩
  rw [show N1 + N2 + 1 + m = N1 + N2 + m + 1 by lib_nat]
  refine ev_call P x (N1 + N2 + m) i a va w ca d ?_ ?_
  · rw [e_a]; exact h1 (N2 + m + 1)
  · rw [e_c]; exact h2 (N1 + m)

end

end Found.Pnp2970

#print axioms Found.Pnp2970.ev_x
#print axioms Found.Pnp2970.ev_nl
#print axioms Found.Pnp2970.ev_cn
#print axioms Found.Pnp2970.ev_hd
#print axioms Found.Pnp2970.ev_tl
#print axioms Found.Pnp2970.ev_ifn0
#print axioms Found.Pnp2970.ev_ifn1
#print axioms Found.Pnp2970.ev_call
#print axioms Found.Pnp2970.e_a
#print axioms Found.Pnp2970.e_b
#print axioms Found.Pnp2970.e_c
#print axioms Found.Pnp2970.Ev_x
#print axioms Found.Pnp2970.Ev_nl
#print axioms Found.Pnp2970.Ev_cn
#print axioms Found.Pnp2970.Ev_hd
#print axioms Found.Pnp2970.Ev_tl
#print axioms Found.Pnp2970.Ev_ifn0
#print axioms Found.Pnp2970.Ev_ifn1
#print axioms Found.Pnp2970.Ev_call
