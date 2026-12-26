/-
  T330 piece 2979. found/Pnp2979 -- cell 3, step C3-7 (s3, TL4e): evaluation laws with a size bound.
  EvB P x e w d M says that from some budget on the instrumented semantics evaluates e on x to w in d steps with all
  values seen of code length at most M. The laws evm_x ... evm_call compute the instrumented result of each
  expression form from those of its parts at one budget, and EvB_x ... EvB_call lift them, with one bound M for the
  whole evaluation. EvB gives Ev (evB_ev).
    * EvB, evm_x, evm_nl, evm_cn, evm_hd, evm_tl, evm_ifn0, evm_ifn1, evm_call, EvB_x, EvB_nl, EvB_cn, EvB_hd, EvB_tl,
      EvB_ifn0, EvB_ifn1, EvB_call, EvB_mono, evB_ev, e_s, e_s1, e_a', e_b', e_c'.
  CIC dependence: none.
-/
import found.Pnp2975
import found.Pnp2970
namespace Found.Pnp2979
set_option autoImplicit false
open Found.Pnp2963
open Found.Pnp2965 (cV)
open Found.Pnp2975

def EvB (P : List E) (x : V) (e : E) (w : V) (d M : Nat) : Prop :=
  Exists fun N : Nat => forall k : Nat, Exists fun m : Nat => m <= M /\ evm P (N + k) x e = some (w, d, m)

section
variable (P : List E) (x : V) (k : Nat)

theorem evm_x : evm P (k + 1) x .x = some (x, 1, (cV x).length) := rfl
theorem evm_nl : evm P (k + 1) x .nl = some (.nil, 1, (cV x).length) := rfl

theorem evm_cn (a b : E) (va vb : V) (ca cb ma mb : Nat) (ha : evm P (k + 1) x a = some (va, ca, ma))
    (hb : evm P (k + 1) x b = some (vb, cb, mb)) :
    evm P (k + 1) x (.cn a b) = some (.cons va vb, ca + cb + 2, mx (mx ma mb) (cV (.cons va vb)).length) := by
  have ha' : evmx P (fun v e => evm P k v e) x a = some (va, ca, ma) := ha
  have hb' : evmx P (fun v e => evm P k v e) x b = some (vb, cb, mb) := hb
  show (match evmx P (fun v e => evm P k v e) x a with
    | none => none
    | some (va, ca, ma) => match evmx P (fun v e => evm P k v e) x b with
      | none => none
      | some (vb, cb, mb) => some (V.cons va vb, ca + cb + 2, mx (mx ma mb) (cV (.cons va vb)).length)) = _
  rw [ha', hb']

theorem evm_hd (a : E) (va : V) (ca ma : Nat) (ha : evm P (k + 1) x a = some (va, ca, ma)) :
    evm P (k + 1) x (.hd a) = some (hdV va, ca + 2, ma) := by
  have ha' : evmx P (fun v e => evm P k v e) x a = some (va, ca, ma) := ha
  show (match evmx P (fun v e => evm P k v e) x a with
    | none => none
    | some (v, c, m) => some (hdV v, c + 2, m)) = _
  rw [ha']

theorem evm_tl (a : E) (va : V) (ca ma : Nat) (ha : evm P (k + 1) x a = some (va, ca, ma)) :
    evm P (k + 1) x (.tl a) = some (tlV va, ca + 2, ma) := by
  have ha' : evmx P (fun v e => evm P k v e) x a = some (va, ca, ma) := ha
  show (match evmx P (fun v e => evm P k v e) x a with
    | none => none
    | some (v, c, m) => some (tlV v, c + 2, m)) = _
  rw [ha']

theorem evm_ifn0 (c t f : E) (cc dt mc mt : Nat) (w : V) (hc : evm P (k + 1) x c = some (.nil, cc, mc))
    (ht : evm P (k + 1) x t = some (w, dt, mt)) : evm P (k + 1) x (.ifn c t f) = some (w, cc + 2 + dt, mx mc mt) := by
  have hc' : evmx P (fun v e => evm P k v e) x c = some (.nil, cc, mc) := hc
  have ht' : evmx P (fun v e => evm P k v e) x t = some (w, dt, mt) := ht
  show (match evmx P (fun v e => evm P k v e) x c with
    | none => none
    | some (.nil, cc, mc) => match evmx P (fun v e => evm P k v e) x t with
      | none => none
      | some (w, d, m) => some (w, cc + 2 + d, mx mc m)
    | some (.cons _ _, cc, mc) => match evmx P (fun v e => evm P k v e) x f with
      | none => none
      | some (w, d, m) => some (w, cc + 2 + d, mx mc m)) = _
  rw [hc', ht']

theorem evm_ifn1 (c t f : E) (cc df mc mf : Nat) (w p q : V) (hc : evm P (k + 1) x c = some (.cons p q, cc, mc))
    (hf : evm P (k + 1) x f = some (w, df, mf)) : evm P (k + 1) x (.ifn c t f) = some (w, cc + 2 + df, mx mc mf) := by
  have hc' : evmx P (fun v e => evm P k v e) x c = some (.cons p q, cc, mc) := hc
  have hf' : evmx P (fun v e => evm P k v e) x f = some (w, df, mf) := hf
  show (match evmx P (fun v e => evm P k v e) x c with
    | none => none
    | some (.nil, cc, mc) => match evmx P (fun v e => evm P k v e) x t with
      | none => none
      | some (w, d, m) => some (w, cc + 2 + d, mx mc m)
    | some (.cons _ _, cc, mc) => match evmx P (fun v e => evm P k v e) x f with
      | none => none
      | some (w, d, m) => some (w, cc + 2 + d, mx mc m)) = _
  rw [hc', hf']

theorem evm_call (i : Nat) (a : E) (va w : V) (ca d ma mb : Nat) (ha : evm P (k + 1) x a = some (va, ca, ma))
    (hb : evm P k va (nthE P i) = some (w, d, mb)) : evm P (k + 1) x (.call i a) = some (w, ca + 2 + d, mx ma mb) := by
  have ha' : evmx P (fun v e => evm P k v e) x a = some (va, ca, ma) := ha
  show (match evmx P (fun v e => evm P k v e) x a with
    | none => none
    | some (v, c, m) => match evm P k v (nthE P i) with
      | none => none
      | some (w, d, mb) => some (w, c + 2 + d, mx m mb)) = _
  rw [ha']
  show (match evm P k va (nthE P i) with
    | none => none
    | some (w, d, mb) => some (w, ca + 2 + d, mx ma mb)) = _
  rw [hb]

end

theorem e_a' (N1 N2 k : Nat) : N1 + (N2 + k + 1) = N1 + N2 + k + 1 := by lib_nat
theorem e_b' (N1 N2 k : Nat) : N2 + (N1 + k + 1) = N1 + N2 + k + 1 := by lib_nat
theorem e_c' (N1 N2 k : Nat) : N2 + (N1 + k) = N1 + N2 + k := by lib_nat

theorem e_s (N1 N2 m : Nat) : N1 + N2 + 1 + m = N1 + N2 + m + 1 := by lib_nat
theorem e_s1 (N1 m : Nat) : N1 + 1 + m = N1 + m + 1 := by lib_nat

section
variable (P : List E) (x : V) (M : Nat)

theorem EvB_x (h : (cV x).length <= M) : EvB P x .x x 1 M :=
  ⟨1, fun k => ⟨_, h, by rw [Nat.add_comm]; exact evm_x P x k⟩⟩
theorem EvB_nl (h : (cV x).length <= M) : EvB P x .nl .nil 1 M :=
  ⟨1, fun k => ⟨_, h, by rw [Nat.add_comm]; exact evm_nl P x k⟩⟩

theorem EvB_cn (a b : E) (va vb : V) (ca cb : Nat) (ha : EvB P x a va ca M) (hb : EvB P x b vb cb M)
    (hv : (cV (.cons va vb)).length <= M) : EvB P x (.cn a b) (.cons va vb) (ca + cb + 2) M := by
  have ⟨N1, h1⟩ := ha
  have ⟨N2, h2⟩ := hb
  refine ⟨N1 + N2 + 1, fun k => ?_⟩
  have ⟨ma, hma, ea⟩ := h1 (N2 + k + 1)
  have ⟨mb, hmb, eb⟩ := h2 (N1 + k + 1)
  rw [e_a'] at ea
  rw [e_b'] at eb
  refine ⟨_, mx_le _ _ _ (mx_le _ _ _ hma hmb) hv, ?_⟩
  rw [e_s]
  exact evm_cn P x (N1 + N2 + k) a b va vb ca cb ma mb ea eb

theorem EvB_hd (a : E) (va : V) (ca : Nat) (ha : EvB P x a va ca M) : EvB P x (.hd a) (hdV va) (ca + 2) M := by
  have ⟨N1, h1⟩ := ha
  refine ⟨N1 + 1, fun k => ?_⟩
  have ⟨ma, hma, ea⟩ := h1 (k + 1)
  refine ⟨ma, hma, ?_⟩
  rw [e_s1]
  exact evm_hd P x (N1 + k) a va ca ma ea

theorem EvB_tl (a : E) (va : V) (ca : Nat) (ha : EvB P x a va ca M) : EvB P x (.tl a) (tlV va) (ca + 2) M := by
  have ⟨N1, h1⟩ := ha
  refine ⟨N1 + 1, fun k => ?_⟩
  have ⟨ma, hma, ea⟩ := h1 (k + 1)
  refine ⟨ma, hma, ?_⟩
  rw [e_s1]
  exact evm_tl P x (N1 + k) a va ca ma ea

theorem EvB_ifn0 (c t f : E) (cc dt : Nat) (w : V) (hc : EvB P x c .nil cc M) (ht : EvB P x t w dt M) :
    EvB P x (.ifn c t f) w (cc + 2 + dt) M := by
  have ⟨N1, h1⟩ := hc
  have ⟨N2, h2⟩ := ht
  refine ⟨N1 + N2 + 1, fun k => ?_⟩
  have ⟨mc, hmc, ec⟩ := h1 (N2 + k + 1)
  have ⟨mt, hmt, et⟩ := h2 (N1 + k + 1)
  rw [e_a'] at ec
  rw [e_b'] at et
  refine ⟨_, mx_le _ _ _ hmc hmt, ?_⟩
  rw [e_s]
  exact evm_ifn0 P x (N1 + N2 + k) c t f cc dt mc mt w ec et

theorem EvB_ifn1 (c t f : E) (cc df : Nat) (w p q : V) (hc : EvB P x c (.cons p q) cc M) (hf : EvB P x f w df M) :
    EvB P x (.ifn c t f) w (cc + 2 + df) M := by
  have ⟨N1, h1⟩ := hc
  have ⟨N2, h2⟩ := hf
  refine ⟨N1 + N2 + 1, fun k => ?_⟩
  have ⟨mc, hmc, ec⟩ := h1 (N2 + k + 1)
  have ⟨mf, hmf, ef⟩ := h2 (N1 + k + 1)
  rw [e_a'] at ec
  rw [e_b'] at ef
  refine ⟨_, mx_le _ _ _ hmc hmf, ?_⟩
  rw [e_s]
  exact evm_ifn1 P x (N1 + N2 + k) c t f cc df mc mf w p q ec ef

theorem EvB_call (i : Nat) (a : E) (va w : V) (ca d : Nat) (ha : EvB P x a va ca M) (hb : EvB P va (nthE P i) w d M) :
    EvB P x (.call i a) w (ca + 2 + d) M := by
  have ⟨N1, h1⟩ := ha
  have ⟨N2, h2⟩ := hb
  refine ⟨N1 + N2 + 1, fun k => ?_⟩
  have ⟨ma, hma, ea⟩ := h1 (N2 + k + 1)
  have ⟨mb, hmb, eb⟩ := h2 (N1 + k)
  rw [e_a'] at ea
  rw [e_c'] at eb
  refine ⟨_, mx_le _ _ _ hma hmb, ?_⟩
  rw [e_s]
  exact evm_call P x (N1 + N2 + k) i a va w ca d ma mb ea eb

end

theorem EvB_mono (P : List E) (x : V) (e : E) (w : V) (d M M' : Nat) (hM : M <= M') (h : EvB P x e w d M) :
    EvB P x e w d M' := by
  have ⟨N, hN⟩ := h
  refine ⟨N, fun k => ?_⟩
  have ⟨m, hm, ek⟩ := hN k
  exact ⟨m, Nat.le_trans hm hM, ek⟩

theorem evB_ev (P : List E) (x : V) (e : E) (w : V) (d M : Nat) (h : EvB P x e w d M) :
    Found.Pnp2970.Ev P x e w d := by
  have ⟨N, hN⟩ := h
  refine ⟨N, fun k => ?_⟩
  have ⟨m, _, ek⟩ := hN k
  exact evm_ev P (N + k) x e w d m ek

end Found.Pnp2979

#print axioms Found.Pnp2979.evm_x
#print axioms Found.Pnp2979.evm_nl
#print axioms Found.Pnp2979.evm_cn
#print axioms Found.Pnp2979.evm_hd
#print axioms Found.Pnp2979.evm_tl
#print axioms Found.Pnp2979.evm_ifn0
#print axioms Found.Pnp2979.evm_ifn1
#print axioms Found.Pnp2979.evm_call
#print axioms Found.Pnp2979.e_a'
#print axioms Found.Pnp2979.e_b'
#print axioms Found.Pnp2979.e_c'
#print axioms Found.Pnp2979.e_s
#print axioms Found.Pnp2979.e_s1
#print axioms Found.Pnp2979.EvB_x
#print axioms Found.Pnp2979.EvB_nl
#print axioms Found.Pnp2979.EvB_cn
#print axioms Found.Pnp2979.EvB_hd
#print axioms Found.Pnp2979.EvB_tl
#print axioms Found.Pnp2979.EvB_ifn0
#print axioms Found.Pnp2979.EvB_ifn1
#print axioms Found.Pnp2979.EvB_call
#print axioms Found.Pnp2979.EvB_mono
#print axioms Found.Pnp2979.evB_ev
