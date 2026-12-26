/-
  T330 piece 2977. found/Pnp2977 -- cell 3, step C3-7 (s3, TL4c): every state of a run stays small.
  Good M EM s says that all frames and values of s are within the bounds of Pnp2976 (values of code length at most M,
  expressions of code length at most EM). Seg s d t says that d steps lead from s to t and every state on the way is
  good; segments compose (seg_comp). By induction on the instrumented semantics, an evaluation of e at x whose size m
  is at most M runs through good states only (seg_evx, seg_ev), provided e and every body of P have codes of length
  at most EM. Sub-expressions and call indices are bounded by the code of their parent (sub_* lemmas), and the size
  returned by evm also bounds the value computed (evm_out).
    * enc_l, enc_r, sub_*, hd_sz, tl_sz, cV_ge2, evmx_out, evm_out, Good, Seg, seg_cast, seg_comp, seg1, seg_evx,
      seg_ev, seg_top.
  CIC dependence: none.
-/
import found.Pnp2976
import found.Pnp2967
namespace Found.Pnp2977
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf147 (tr_len)
open Found.Owf140 (enc_len)
open Found.Pnp2963
open Found.Pnp2964
open Found.Pnp2965
open Found.Pnp2975 (mx le_mxl le_mxr evmx evm evmx_arg)
open Found.Pnp2976

theorem enc_l (x y : List Bool) : x.length <= (enc x y).length := by
  rw [enc_len]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))

theorem enc_r (x y : List Bool) : y.length <= (enc x y).length := by
  rw [enc_len]
  exact Nat.le_add_left _ _

theorem sub_cn1 (a b : E) : (cE a).length <= (cE (.cn a b)).length := Nat.le_trans (enc_l _ _) (enc_r _ _)
theorem sub_cn2 (a b : E) : (cE b).length <= (cE (.cn a b)).length := Nat.le_trans (enc_r _ _) (enc_r _ _)
theorem sub_hd (e : E) : (cE e).length <= (cE (.hd e)).length := enc_r _ _
theorem sub_tl (e : E) : (cE e).length <= (cE (.tl e)).length := enc_r _ _
theorem sub_if1 (c t f : E) : (cE c).length <= (cE (.ifn c t f)).length := Nat.le_trans (enc_l _ _) (enc_r _ _)
theorem sub_if2 (c t f : E) : (cE t).length <= (cE (.ifn c t f)).length :=
  Nat.le_trans (enc_l _ _) (Nat.le_trans (enc_r _ _) (enc_r _ _))
theorem sub_if3 (c t f : E) : (cE f).length <= (cE (.ifn c t f)).length :=
  Nat.le_trans (enc_r _ _) (Nat.le_trans (enc_r _ _) (enc_r _ _))
theorem sub_ca1 (i : Nat) (e : E) : (cE e).length <= (cE (.call i e)).length := Nat.le_trans (enc_r _ _) (enc_r _ _)
theorem sub_ca2 (i : Nat) (e : E) : i <= (cE (.call i e)).length := by
  have h := Nat.le_trans (enc_l (tr i) (cE e)) (enc_r (tr 6) _)
  rw [tr_len] at h
  exact h

theorem hd_sz : forall v : V, (cV (hdV v)).length <= (cV v).length
  | .nil => Nat.le_refl _
  | .cons a b => enc_l (cV a) (cV b)
theorem tl_sz : forall v : V, (cV (tlV v)).length <= (cV v).length
  | .nil => Nat.le_refl _
  | .cons a b => enc_r (cV a) (cV b)
theorem cV_ge2 : forall v : V, 2 <= (cV v).length
  | .nil => Nat.le_refl _
  | .cons a b => by
    show 2 <= (enc (cV a) (cV b)).length
    rw [enc_len]
    exact Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_add_right _ _)

section
variable (P : List E) (r : V -> E -> Option (V × Nat × Nat))

theorem evmx_out (hr : forall v e w d m, r v e = some (w, d, m) -> (cV w).length <= m) (x : V) :
    forall (e : E) (w : V) (d m : Nat), evmx P r x e = some (w, d, m) -> (cV w).length <= m
  | .x, _, _, _, h => by cases h; exact Nat.le_refl _
  | .nl, _, _, _, h => by cases h; exact cV_ge2 x
  | .cn a b, w, d, m, h => by
    revert h
    show (match evmx P r x a with
      | none => none
      | some (va, ca, ma) => match evmx P r x b with
        | none => none
        | some (vb, cb, mb) => some (V.cons va vb, ca + cb + 2, mx (mx ma mb) (cV (.cons va vb)).length)) = some (w, d, m) -> _
    cases evmx P r x a with
    | none => intro h; cases h
    | some pa =>
      cases pa with
      | mk va p2 =>
        cases p2 with
        | mk ca ma =>
          cases evmx P r x b with
          | none => intro h; cases h
          | some pb =>
            cases pb with
            | mk vb q2 =>
              cases q2 with
              | mk cb mb =>
                intro h
                cases h
                exact le_mxr _ _
  | .hd e, w, d, m, h => by
    revert h
    show (match evmx P r x e with
      | none => none
      | some (v, c, m) => some (hdV v, c + 2, m)) = some (w, d, m) -> _
    cases he : evmx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v p2 =>
        cases p2 with
        | mk c m0 =>
          intro h
          cases h
          exact Nat.le_trans (hd_sz v) (evmx_out hr x e _ _ _ he)
  | .tl e, w, d, m, h => by
    revert h
    show (match evmx P r x e with
      | none => none
      | some (v, c, m) => some (tlV v, c + 2, m)) = some (w, d, m) -> _
    cases he : evmx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v p2 =>
        cases p2 with
        | mk c m0 =>
          intro h
          cases h
          exact Nat.le_trans (tl_sz v) (evmx_out hr x e _ _ _ he)
  | .ifn c t f, w, d, m, h => by
    revert h
    show (match evmx P r x c with
      | none => none
      | some (.nil, cc, mc) => match evmx P r x t with
        | none => none
        | some (w, d, m) => some (w, cc + 2 + d, mx mc m)
      | some (.cons _ _, cc, mc) => match evmx P r x f with
        | none => none
        | some (w, d, m) => some (w, cc + 2 + d, mx mc m)) = some (w, d, m) -> _
    cases evmx P r x c with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk vc p2 =>
        cases p2 with
        | mk cc mc =>
          cases vc with
          | nil =>
            cases ht : evmx P r x t with
            | none => intro h; cases h
            | some q =>
              cases q with
              | mk w' q2 =>
                cases q2 with
                | mk d' m' =>
                  intro h
                  cases h
                  exact Nat.le_trans (evmx_out hr x t _ _ _ ht) (le_mxr _ _)
          | cons p1 p2 =>
            cases hf : evmx P r x f with
            | none => intro h; cases h
            | some q =>
              cases q with
              | mk w' q2 =>
                cases q2 with
                | mk d' m' =>
                  intro h
                  cases h
                  exact Nat.le_trans (evmx_out hr x f _ _ _ hf) (le_mxr _ _)
  | .call i e, w, d, m, h => by
    revert h
    show (match evmx P r x e with
      | none => none
      | some (v, c, m) => match r v (nthE P i) with
        | none => none
        | some (w, d, mb) => some (w, c + 2 + d, mx m mb)) = some (w, d, m) -> _
    cases evmx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v p2 =>
        cases p2 with
        | mk c m0 =>
          show (match r v (nthE P i) with
            | none => none
            | some (w, d, mb) => some (w, c + 2 + d, mx m0 mb)) = some (w, d, m) -> _
          cases hb : r v (nthE P i) with
          | none => intro h; cases h
          | some q =>
            cases q with
            | mk w' q2 =>
              cases q2 with
              | mk d' mb =>
                intro h
                cases h
                exact Nat.le_trans (hr _ _ _ _ _ hb) (le_mxr _ _)

end

theorem evm_out (P : List E) : forall (n : Nat) (x : V) (e : E) (w : V) (d m : Nat),
    evm P n x e = some (w, d, m) -> (cV w).length <= m
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, x, e, w, d, m, h =>
    evmx_out P (fun v e => evm P n v e) (fun v e w d m hv => evm_out P n v e w d m hv) x e w d m h


def Good (M EM : Nat) (s : St) : Prop := AllK M EM s.1 /\ AllV M s.2

def Seg (P : List E) (M EM : Nat) (s : St) (d : Nat) (t : St) : Prop :=
  run P d s = t /\ forall i, i <= d -> Good M EM (run P i s)

theorem seg_cast {P : List E} {M EM : Nat} {s t : St} {d d' : Nat} (h : d' = d) (g : Seg P M EM s d t) :
    Seg P M EM s d' t := by
  rw [h]
  exact g

theorem seg_comp {P : List E} {M EM : Nat} {s t u : St} {a b : Nat} (g1 : Seg P M EM s a t) (g2 : Seg P M EM t b u) :
    Seg P M EM s (a + b) u := by
  refine ⟨?_, ?_⟩
  · rw [run_add, g1.1]
    exact g2.1
  · intro i hi
    cases Nat.lt_or_ge a i with
    | inl hlt =>
      have ⟨j, hj⟩ := Found.Pnp2967.le_ex (Nat.le_of_lt hlt)
      rw [hj, run_add, g1.1]
      exact g2.2 j (Found.Owf3.add_cancel_le a j b (by rw [← hj]; exact hi))
    | inr hge => exact g1.2 i hge

theorem seg1 {P : List E} {M EM : Nat} {s : St} (h0 : Good M EM s) (h1 : Good M EM (mstep P s)) :
    Seg P M EM s 1 (mstep P s) := by
  refine ⟨rfl, ?_⟩
  intro i hi
  cases i with
  | zero => exact h0
  | succ j =>
    cases j with
    | zero => exact h1
    | succ k => exact absurd (Nat.le_of_succ_le_succ hi) (Nat.not_succ_le_zero k)

def BodOK (P : List E) (EM : Nat) : Prop := forall i, (cE (nthE P i)).length <= EM

theorem e_cn4 (ca cb : Nat) : ca + cb + 2 = 1 + (ca + (cb + 1)) := by lib_nat
theorem e_hd3 (c : Nat) : c + 2 = 1 + (c + 1) := by lib_nat
theorem e_if3 (cc d : Nat) : cc + 2 + d = 1 + (cc + (1 + d)) := by lib_nat

section
variable (P : List E) (M EM : Nat) (r : V -> E -> Option (V × Nat × Nat))

/-- **an evaluation whose size is at most M runs through good states only.** -/
theorem seg_evx (hB : BodOK P EM)
    (hro : forall v e w d m, r v e = some (w, d, m) -> (cV w).length <= m)
    (hr : forall v e w d m, r v e = some (w, d, m) -> (cE e).length <= EM -> m <= M ->
      forall (ks : List K) (vs : List V), AllK M EM ks -> AllV M vs -> Seg P M EM (.ev e v :: ks, vs) d (ks, w :: vs))
    (x : V) : forall (e : E) (w : V) (d m : Nat), evmx P r x e = some (w, d, m) -> (cE e).length <= EM -> m <= M ->
      forall (ks : List K) (vs : List V), AllK M EM ks -> AllV M vs -> Seg P M EM (.ev e x :: ks, vs) d (ks, w :: vs)
  | .x, w, d, m, h, he, hm, ks, vs, hk, hv => by
    cases h
    exact seg1 ⟨⟨⟨he, hm⟩, hk⟩, hv⟩ ⟨hk, ⟨hm, hv⟩⟩
  | .nl, w, d, m, h, he, hm, ks, vs, hk, hv => by
    cases h
    exact seg1 ⟨⟨⟨he, hm⟩, hk⟩, hv⟩ ⟨hk, ⟨Nat.le_trans (cV_ge2 x) hm, hv⟩⟩
  | .cn a b, w, d, m, h, he, hm, ks, vs, hk, hv => by
    have hxa := evmx_arg P r x (.cn a b) w d m h
    revert h
    show (match evmx P r x a with
      | none => none
      | some (va, ca, ma) => match evmx P r x b with
        | none => none
        | some (vb, cb, mb) => some (V.cons va vb, ca + cb + 2, mx (mx ma mb) (cV (.cons va vb)).length)) = some (w, d, m) -> _
    cases ha : evmx P r x a with
    | none => intro h; cases h
    | some pa =>
      cases pa with
      | mk va p2 =>
        cases p2 with
        | mk ca ma =>
          cases hb : evmx P r x b with
          | none => intro h; cases h
          | some pb =>
            cases pb with
            | mk vb q2 =>
              cases q2 with
              | mk cb mb =>
                intro h
                cases h
                have hma : ma <= M := Nat.le_trans (Nat.le_trans (le_mxl ma mb) (le_mxl _ _)) hm
                have hmb : mb <= M := Nat.le_trans (Nat.le_trans (le_mxr ma mb) (le_mxl _ _)) hm
                have hxM : (cV x).length <= M := Nat.le_trans hxa hm
                have hea := Nat.le_trans (sub_cn1 a b) he
                have heb := Nat.le_trans (sub_cn2 a b) he
                have hva : (cV va).length <= M := Nat.le_trans (evmx_out P r hro x a _ _ _ ha) hma
                have hvb : (cV vb).length <= M := Nat.le_trans (evmx_out P r hro x b _ _ _ hb) hmb
                have hvab : (cV (.cons va vb)).length <= M := Nat.le_trans (le_mxr _ _) hm
                have k1 : AllK M EM (.ev b x :: .mk :: ks) := ⟨⟨heb, hxM⟩, ⟨True.intro, hk⟩⟩
                have g0 := seg1 (P := P) (s := (.ev (.cn a b) x :: ks, vs)) ⟨⟨⟨he, hxM⟩, hk⟩, hv⟩ ⟨⟨⟨hea, hxM⟩, k1⟩, hv⟩
                have g1 := seg_evx hB hro hr x a va ca ma ha hea hma (.ev b x :: .mk :: ks) vs k1 hv
                have g2 := seg_evx hB hro hr x b vb cb mb hb heb hmb (.mk :: ks) (va :: vs) ⟨True.intro, hk⟩ ⟨hva, hv⟩
                have g3 := seg1 (P := P) (s := (.mk :: ks, vb :: va :: vs)) ⟨⟨True.intro, hk⟩, ⟨hvb, ⟨hva, hv⟩⟩⟩ ⟨hk, ⟨hvab, hv⟩⟩
                exact seg_cast (e_cn4 ca cb) (seg_comp g0 (seg_comp g1 (seg_comp g2 g3)))
  | .hd e, w, d, m, h, he, hm, ks, vs, hk, hv => by
    have hxa := evmx_arg P r x (.hd e) w d m h
    revert h
    show (match evmx P r x e with
      | none => none
      | some (v, c, m) => some (hdV v, c + 2, m)) = some (w, d, m) -> _
    cases hee : evmx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v p2 =>
        cases p2 with
        | mk c m0 =>
          intro h
          cases h
          have hxM : (cV x).length <= M := Nat.le_trans hxa hm
          have he1 := Nat.le_trans (sub_hd e) he
          have hvM : (cV v).length <= M := Nat.le_trans (evmx_out P r hro x e _ _ _ hee) hm
          have g0 := seg1 (P := P) (s := (.ev (.hd e) x :: ks, vs)) ⟨⟨⟨he, hxM⟩, hk⟩, hv⟩ ⟨⟨⟨he1, hxM⟩, ⟨True.intro, hk⟩⟩, hv⟩
          have g1 := seg_evx hB hro hr x e v c _ hee he1 hm (.ah :: ks) vs ⟨True.intro, hk⟩ hv
          have g2 := seg1 (P := P) (s := (.ah :: ks, v :: vs)) ⟨⟨True.intro, hk⟩, ⟨hvM, hv⟩⟩ ⟨hk, ⟨Nat.le_trans (hd_sz v) hvM, hv⟩⟩
          exact seg_cast (e_hd3 c) (seg_comp g0 (seg_comp g1 g2))
  | .tl e, w, d, m, h, he, hm, ks, vs, hk, hv => by
    have hxa := evmx_arg P r x (.tl e) w d m h
    revert h
    show (match evmx P r x e with
      | none => none
      | some (v, c, m) => some (tlV v, c + 2, m)) = some (w, d, m) -> _
    cases hee : evmx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v p2 =>
        cases p2 with
        | mk c m0 =>
          intro h
          cases h
          have hxM : (cV x).length <= M := Nat.le_trans hxa hm
          have he1 := Nat.le_trans (sub_tl e) he
          have hvM : (cV v).length <= M := Nat.le_trans (evmx_out P r hro x e _ _ _ hee) hm
          have g0 := seg1 (P := P) (s := (.ev (.tl e) x :: ks, vs)) ⟨⟨⟨he, hxM⟩, hk⟩, hv⟩ ⟨⟨⟨he1, hxM⟩, ⟨True.intro, hk⟩⟩, hv⟩
          have g1 := seg_evx hB hro hr x e v c _ hee he1 hm (.at :: ks) vs ⟨True.intro, hk⟩ hv
          have g2 := seg1 (P := P) (s := (.at :: ks, v :: vs)) ⟨⟨True.intro, hk⟩, ⟨hvM, hv⟩⟩ ⟨hk, ⟨Nat.le_trans (tl_sz v) hvM, hv⟩⟩
          exact seg_cast (e_hd3 c) (seg_comp g0 (seg_comp g1 g2))
  | .ifn c t f, w, d, m, h, he, hm, ks, vs, hk, hv => by
    have hxa := evmx_arg P r x (.ifn c t f) w d m h
    have hxM : (cV x).length <= M := Nat.le_trans hxa hm
    have hc1 := Nat.le_trans (sub_if1 c t f) he
    have ht1 := Nat.le_trans (sub_if2 c t f) he
    have hf1 := Nat.le_trans (sub_if3 c t f) he
    have kb : AllK M EM (.br t f x :: ks) := ⟨⟨ht1, hf1, hxM⟩, hk⟩
    revert h
    show (match evmx P r x c with
      | none => none
      | some (.nil, cc, mc) => match evmx P r x t with
        | none => none
        | some (w, d, m) => some (w, cc + 2 + d, mx mc m)
      | some (.cons _ _, cc, mc) => match evmx P r x f with
        | none => none
        | some (w, d, m) => some (w, cc + 2 + d, mx mc m)) = some (w, d, m) -> _
    cases hcc : evmx P r x c with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk vc p2 =>
        cases p2 with
        | mk cc mc =>
          cases vc with
          | nil =>
            cases ht : evmx P r x t with
            | none => intro h; cases h
            | some q =>
              cases q with
              | mk w' q2 =>
                cases q2 with
                | mk d' m' =>
                  intro h
                  cases h
                  have hmc : mc <= M := Nat.le_trans (le_mxl _ _) hm
                  have hm' : m' <= M := Nat.le_trans (le_mxr _ _) hm
                  have hvc : (cV V.nil).length <= M := Nat.le_trans (evmx_out P r hro x c _ _ _ hcc) hmc
                  have g0 := seg1 (P := P) (s := (.ev (.ifn c t f) x :: ks, vs)) ⟨⟨⟨he, hxM⟩, hk⟩, hv⟩ ⟨⟨⟨hc1, hxM⟩, kb⟩, hv⟩
                  have g1 := seg_evx hB hro hr x c .nil cc mc hcc hc1 hmc (.br t f x :: ks) vs kb hv
                  have g2 := seg1 (P := P) (s := (.br t f x :: ks, V.nil :: vs)) ⟨kb, ⟨hvc, hv⟩⟩ ⟨⟨⟨ht1, hxM⟩, hk⟩, hv⟩
                  have g3 := seg_evx hB hro hr x t _ _ _ ht ht1 hm' ks vs hk hv
                  exact seg_cast (e_if3 cc d') (seg_comp g0 (seg_comp g1 (seg_comp g2 g3)))
          | cons p1 p2 =>
            cases hf : evmx P r x f with
            | none => intro h; cases h
            | some q =>
              cases q with
              | mk w' q2 =>
                cases q2 with
                | mk d' m' =>
                  intro h
                  cases h
                  have hmc : mc <= M := Nat.le_trans (le_mxl _ _) hm
                  have hm' : m' <= M := Nat.le_trans (le_mxr _ _) hm
                  have hvc : (cV (V.cons p1 p2)).length <= M := Nat.le_trans (evmx_out P r hro x c _ _ _ hcc) hmc
                  have g0 := seg1 (P := P) (s := (.ev (.ifn c t f) x :: ks, vs)) ⟨⟨⟨he, hxM⟩, hk⟩, hv⟩ ⟨⟨⟨hc1, hxM⟩, kb⟩, hv⟩
                  have g1 := seg_evx hB hro hr x c (.cons p1 p2) cc mc hcc hc1 hmc (.br t f x :: ks) vs kb hv
                  have g2 := seg1 (P := P) (s := (.br t f x :: ks, V.cons p1 p2 :: vs)) ⟨kb, ⟨hvc, hv⟩⟩ ⟨⟨⟨hf1, hxM⟩, hk⟩, hv⟩
                  have g3 := seg_evx hB hro hr x f _ _ _ hf hf1 hm' ks vs hk hv
                  exact seg_cast (e_if3 cc d') (seg_comp g0 (seg_comp g1 (seg_comp g2 g3)))
  | .call i e, w, d, m, h, he, hm, ks, vs, hk, hv => by
    have hxa := evmx_arg P r x (.call i e) w d m h
    have hxM : (cV x).length <= M := Nat.le_trans hxa hm
    have he1 := Nat.le_trans (sub_ca1 i e) he
    have hi1 : i <= EM := Nat.le_trans (sub_ca2 i e) he
    revert h
    show (match evmx P r x e with
      | none => none
      | some (v, c, m) => match r v (nthE P i) with
        | none => none
        | some (w, d, mb) => some (w, c + 2 + d, mx m mb)) = some (w, d, m) -> _
    cases hee : evmx P r x e with
    | none => intro h; cases h
    | some p =>
      cases p with
      | mk v p2 =>
        cases p2 with
        | mk c m0 =>
          show (match r v (nthE P i) with
            | none => none
            | some (w, d, mb) => some (w, c + 2 + d, mx m0 mb)) = some (w, d, m) -> _
          cases hb : r v (nthE P i) with
          | none => intro h; cases h
          | some q =>
            cases q with
            | mk w' q2 =>
              cases q2 with
              | mk d' mb =>
                intro h
                cases h
                have hm0 : m0 <= M := Nat.le_trans (le_mxl _ _) hm
                have hmb : mb <= M := Nat.le_trans (le_mxr _ _) hm
                have hvM : (cV v).length <= M := Nat.le_trans (evmx_out P r hro x e _ _ _ hee) hm0
                have g0 := seg1 (P := P) (s := (.ev (.call i e) x :: ks, vs)) ⟨⟨⟨he, hxM⟩, hk⟩, hv⟩ ⟨⟨⟨he1, hxM⟩, ⟨hi1, hk⟩⟩, hv⟩
                have g1 := seg_evx hB hro hr x e v c m0 hee he1 hm0 (.cl i :: ks) vs ⟨hi1, hk⟩ hv
                have g2 := seg1 (P := P) (s := (.cl i :: ks, v :: vs)) ⟨⟨hi1, hk⟩, ⟨hvM, hv⟩⟩ ⟨⟨⟨hB i, hvM⟩, hk⟩, hv⟩
                have g3 := hr v (nthE P i) _ _ _ hb (hB i) hmb ks vs hk hv
                exact seg_cast (e_if3 c d') (seg_comp g0 (seg_comp g1 (seg_comp g2 g3)))

end

theorem seg_ev (P : List E) (M EM : Nat) (hB : BodOK P EM) : forall (n : Nat) (x : V) (e : E) (w : V) (d m : Nat),
    evm P n x e = some (w, d, m) -> (cE e).length <= EM -> m <= M ->
    forall (ks : List K) (vs : List V), AllK M EM ks -> AllV M vs -> Seg P M EM (.ev e x :: ks, vs) d (ks, w :: vs)
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, x, e, w, d, m, h =>
    seg_evx P M EM (fun v e => evm P n v e) hB (fun v e w d m hv => evm_out P n v e w d m hv)
      (fun v e w d m hv => seg_ev P M EM hB n v e w d m hv) x e w d m h

/-- **from the start state, every state of the run is good.** -/
theorem seg_top (P : List E) (M EM n : Nat) (x : V) (e : E) (w : V) (d m : Nat) (hB : BodOK P EM)
    (h : evm P n x e = some (w, d, m)) (he : (cE e).length <= EM) (hm : m <= M) :
    forall i, i <= d -> Good M EM (run P i ([.ev e x], [])) :=
  (seg_ev P M EM hB n x e w d m h he hm [] [] True.intro True.intro).2

end Found.Pnp2977

#print axioms Found.Pnp2977.enc_l
#print axioms Found.Pnp2977.enc_r
#print axioms Found.Pnp2977.sub_cn1
#print axioms Found.Pnp2977.sub_cn2
#print axioms Found.Pnp2977.sub_hd
#print axioms Found.Pnp2977.sub_tl
#print axioms Found.Pnp2977.sub_if1
#print axioms Found.Pnp2977.sub_if2
#print axioms Found.Pnp2977.sub_if3
#print axioms Found.Pnp2977.sub_ca1
#print axioms Found.Pnp2977.sub_ca2
#print axioms Found.Pnp2977.hd_sz
#print axioms Found.Pnp2977.tl_sz
#print axioms Found.Pnp2977.cV_ge2
#print axioms Found.Pnp2977.evmx_out
#print axioms Found.Pnp2977.evm_out
#print axioms Found.Pnp2977.seg_cast
#print axioms Found.Pnp2977.seg_comp
#print axioms Found.Pnp2977.seg1
#print axioms Found.Pnp2977.e_cn4
#print axioms Found.Pnp2977.e_hd3
#print axioms Found.Pnp2977.e_if3
#print axioms Found.Pnp2977.seg_evx
#print axioms Found.Pnp2977.seg_ev
#print axioms Found.Pnp2977.seg_top
