/-
  lang/ConstMod — a constant that is a multiple of a monic H of positive degree modulo m is ≡ 0 (mod m) (P1d3b tool):
  if c ≡ H W (mod m) coefficientwise, then every coefficient of W is ≡ 0 (mod m) — from the top down, the top
  coefficient of W (mod m) times the top coefficient 1 of H is a coefficient of H W at a positive index — and so
  c ≡ (H W)_0 ≡ 0.
    VanMod m W L        the coefficients of W above L are ≡ 0 (mod m)
    van_len             VanMod m W (length W)
    take_congr          VanMod m W L ⇒ W ≡ W.take (L + 1) (mod m)
    top_mod             VanMod m W L ⇒ W_L ≡ 0 (when (H W)_i ≡ 0 for i ≥ 1)
    all_mod             then every W_i ≡ 0
    const_mod           c ≡ H W (mod m) ⇒ c ≡ 0 (mod m)
  Lean 4 core plus lang/ZPMod; proofs by hand, no axioms.
-/
import lang.ZPMod

namespace ConstMod

open NumField ZPDeg ZPDeg2 ZPRed ZPRed2 ZPMod

/-- the coefficients of W above L are ≡ 0 (mod m). -/
def VanMod (m : Int) (W : ZP) (L : Nat) : Prop := ∀ i, Exists fun t : Int => cf W (i + (L + 1)) = m * t

theorem van_len (m : Int) (W : ZP) : VanMod m W W.length := fun i =>
  ⟨0, by rw [(by lib_nat : i + (W.length + 1) = (i + 1) + W.length), cf_len]; lib_int⟩

theorem take_congr (m : Int) (W : ZP) (L : Nat) (hv : VanMod m W L) : PEqMod m W (W.take (L + 1)) := fun i =>
  match split i (L + 1) with
  | Or.inl hi => ⟨0, by rw [cf_take_low W (L + 1) i hi]; lib_int⟩
  | Or.inr ⟨j, hj⟩ =>
    match hv j with
    | ⟨t, ht⟩ => ⟨t, by rw [hj, cf_take_high, ht]; lib_int⟩

theorem top_mod (m : Int) (H : ZP) (hH : Monic H) (n : Nat) (hn : degZ H = n + 1) (W : ZP)
    (hW : ∀ i, Exists fun t : Int => cf (mulZ W H) (i + 1) = m * t)
    (L : Nat) (hv : VanMod m W L) : Exists fun t : Int => cf W L = m * t := by
  have tH := monic_top H hH
  have vanW' : VanAbove (W.take (L + 1)) L := fun i => cf_take_high W (L + 1) i
  have tm := top_mul H (degZ H) tH.1 (W.take (L + 1)) L vanW'
  have c1 : cf (mulZ (W.take (L + 1)) H) (degZ H + L) = cf W L := by
    rw [tm.2, tH.2, cf_take_low W (L + 1) L (Nat.lt_succ_self L)]
    lib_int
  match peqmod_mul m H W (W.take (L + 1)) (take_congr m W L hv) (degZ H + L), hW (n + L) with
  | ⟨t1, h1⟩, ⟨t2, h2⟩ =>
    have e : degZ H + L = n + L + 1 := by rw [hn]; lib_nat
    rw [e] at h1 c1
    exact ⟨t2 - t1, by
      rw [← c1, (by lib_int : cf (mulZ (W.take (L + 1)) H) (n + L + 1)
        = cf (mulZ W H) (n + L + 1) - (cf (mulZ W H) (n + L + 1) - cf (mulZ (W.take (L + 1)) H) (n + L + 1))), h1, h2]
      lib_int⟩

theorem all_mod (m : Int) (H : ZP) (hH : Monic H) (n : Nat) (hn : degZ H = n + 1) (W : ZP)
    (hW : ∀ i, Exists fun t : Int => cf (mulZ W H) (i + 1) = m * t) :
    ∀ L, VanMod m W L → ∀ i, Exists fun t : Int => cf W i = m * t
  | 0, hv, 0 => top_mod m H hH n hn W hW 0 hv
  | 0, hv, i + 1 => hv i
  | L + 1, hv, i => all_mod m H hH n hn W hW L (fun j => match j with
      | 0 => match top_mod m H hH n hn W hW (L + 1) hv with
        | ⟨t, ht⟩ => ⟨t, by rw [zadd]; exact ht⟩
      | j + 1 => match hv j with
        | ⟨t, ht⟩ => ⟨t, by rw [(by lib_nat : j + 1 + (L + 1) = j + (L + 1 + 1))]; exact ht⟩) i

/-- **c ≡ H W (mod m), H monic of positive degree ⇒ c ≡ 0 (mod m)**. -/
theorem const_mod (m : Int) (H : ZP) (hH : Monic H) (n : Nat) (hn : degZ H = n + 1) (c : Int) (W : ZP)
    (h : PEqMod m [c] (mulZ H W)) : Exists fun t : Int => c = m * t :=
  have hW : ∀ i, Exists fun t : Int => cf (mulZ W H) (i + 1) = m * t := fun i =>
    match h (i + 1) with
    | ⟨t, ht⟩ => ⟨-t, by
        have e : cf [c] (i + 1) - cf (mulZ H W) (i + 1) = m * t := ht
        rw [show cf [c] (i + 1) = 0 from cf_nil i, mul_comm_cf H W] at e
        rw [(by lib_int : cf (mulZ W H) (i + 1) = -(0 - cf (mulZ W H) (i + 1))), e]
        lib_int⟩
  match mod_zero_mul m H W (all_mod m H hH n hn W hW W.length (van_len m W)) 0, h 0 with
  | ⟨t1, h1⟩, ⟨t2, h2⟩ => ⟨t2 + t1, by
      have e : c - cf (mulZ H W) 0 = m * t2 := h2
      rw [mul_comm_cf H W, h1] at e
      rw [(by lib_int : c = (c - m * t1) + m * t1), e]
      lib_int⟩

end ConstMod

#print axioms ConstMod.VanMod
#print axioms ConstMod.van_len
#print axioms ConstMod.take_congr
#print axioms ConstMod.top_mod
#print axioms ConstMod.all_mod
#print axioms ConstMod.const_mod
