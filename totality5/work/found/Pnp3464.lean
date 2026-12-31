/-
  T330 piece 3464. found/Pnp3464 -- chain 3, step 18t-11h-20x(c5d-5b): the code length of the final slot list.
  An instantiated wire (index, flag) with index at most B has code length at most iB B (iwire_le), a slot of window 4
  with time at most T, a kind bounded by G and at most k wires of index at most B has code length at most siB T G B k
  (islot_le). Every slot of toSlots n R ps fac f is a variable slot (time 0, pass gate, no wires; mem_vs) or a compiled
  slot instantiated at n (compF_inst), whose wires point below n + (n + #compiled slots) (Pnp3380 slots_wires). So the
  code of the slot list made by the TL term toSlotsT has length at most (n + szA f (A + 1)) (2 siB + 2) + 2 (hTot_code),
  which supplies the hypothesis hTot of vb_toSlotsT (Pnp3460).
    * iB, iwire_le, siB, islot_le, mem_vs, inst_wire, hTot_code.
  CIC dependence: none.
-/
import found.Pnp3462
import found.Pnp3388
import found.Pnp104
namespace Found.Pnp3464
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3304 (slTy encSl encGK gkTy)
open Found.Pnp3332 (WR SR compRF instW instS)
open Found.Pnp3338 (crT toSlotsT den_toSlotsT)
open Found.Pnp3383 (enc_le gB GKle gk_le)
open Found.Pnp3380 (WB allW allS)
open Found.Pnp815 (AF szA dpA)
open LibAccToLCShape (fanA)
open Found.Pnp821 (encA)
open LibAccPrimeList (ModsOK)
open LibAccToLC (VarsOK varSlots)
open LibAccTimedSlots (Slot)
open LibAccLayerC (GK)

variable {G : List Ty}

/-- the code bound of an instantiated wire. -/
def iB (B : Nat) : Nat := (6 * B + 2) + (6 * B + 2) + 2 + 8

theorem iwire_le (B : Nat) (w : Nat × Bool) (h : w.1 <= B) : (cV (vc (.prod .nat .bool) w)).length <= iB B :=
  enc_le _ _ _ _ (Found.Pnp2999.cvN_le _ _ h) (Found.Pnp2999.cvB_le _)

/-- the code bound of an instantiated slot. -/
def siB (T G B k : Nat) : Nat := (6 * T + 2) + (6 * T + 2) + 2 + (gB G + gB G + 2 + (k * (2 * iB B + 2) + 2))

/-- **a slot of time at most T, kind bounded by G, at most k wires of index at most B.** -/
theorem islot_le (T Gk B k : Nat) (hG : 3 <= Gk) (s : Slot) (ht : s.1 <= T) (hg : GKle Gk s.2.1)
    (hw : forall w, List.Mem w s.2.2 -> w.1 <= B) (hk : s.2.2.length <= k) :
    (cV (vc slTy (encSl s))).length <= siB T Gk B k :=
  enc_le _ _ _ _ (Found.Pnp2999.cvN_le _ _ ht) (enc_le _ _ _ _ (gk_le Gk hG s.2.1 hg)
    (Nat.le_trans (Found.Pnp3090.vcL_le (vc (.prod .nat .bool)) (iB B) s.2.2 (fun w hm => iwire_le B w (hw w hm)))
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 2)))

/-- **every variable slot is the pass slot.** -/
theorem mem_vs (s : Slot) : forall n : Nat, List.Mem s (varSlots n) -> s = (0, (GK.passK, []))
  | 0, h => nomatch h
  | n + 1, h => by
    have h' : List.Mem s (varSlots n ++ [(0, (GK.passK, []))]) := h
    cases Found.Pnp104.mem_app_or s _ _ h' with
    | inl h1 => exact mem_vs s n h1
    | inr h2 =>
      cases h2 with
      | head => rfl
      | tail _ h3 => exact nomatch h3

/-- **an instantiated wire stays below off + (n + k).** -/
theorem inst_wire (n k off : Nat) (w : WR) (h : WB n k w) : (instW off w).1 <= off + (n + k) := by
  have hl := Found.Pnp3462.wb_lt n k w h
  cases hw : w.2 with
  | true =>
    have e : instW off w = (off + w.1.1, w.1.2) := by
      unfold instW
      rw [hw]
      rfl
    rw [e]
    exact Nat.add_le_add_left (Nat.le_of_lt hl) off
  | false =>
    have e : instW off w = w.1 := by
      unfold instW
      rw [hw]
      rfl
    rw [e]
    exact Nat.le_trans (Nat.le_of_lt hl) (Nat.le_add_left _ off)

/-- **the code length of the final slot list (hypothesis hTot of vb_toSlotsT).** -/
theorem hTot_code (nt R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (Mt : Nat)
    (bits : Tm G (.list .bool)) (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= Mt) f)
    (Gk K A n Rv : Nat) (ps : List Nat) (hn : den nt r = n) (hRv : den R r = Rv) (hps : den psL r = ps)
    (hG : 3 <= Gk) (hv : VarsOK n f) (hf : fanA f <= K)
    (hc : ModsOK (Found.Pnp3388.CertB fac Gk K) f) (hA : ModsOK (fun m => (fac m).length <= A) f) :
    (cV (vc (.list slTy) (den (toSlotsT nt R psL fac Mt bits) r))).length <=
      (n + szA f * (A + 1)) *
        (2 * siB ((Rv + 1) * dpA f + ps.length + 1) Gk (n + (n + szA f * (A + 1))) K + 2) + 2 := by
  rw [den_toSlotsT nt R psL fac Mt bits r f hb hm, hn, hRv, hps]
  have hQ := Found.Pnp3388.slotsQ Rv ps fac Gk K f hf hc
  have hS := Found.Pnp3380.slots_wires Rv ps fac n f hv
  have hL := Found.Pnp3378.len_compRF Rv ps fac A f hA
  have hall : forall x, List.Mem x (LibAccFqRounds.mapL encSl
      (LibAccToLC.toSlots n Rv ps fac f)) ->
      (cV (vc slTy x)).length <= siB ((Rv + 1) * dpA f + ps.length + 1) Gk (n + (n + szA f * (A + 1))) K := by
    intro x hx
    rw [Found.Pnp3334.mapL_lm] at hx
    match Found.Pnp2599.mem_map' encSl x _ hx with
    | ⟨s, hs, e⟩ =>
      rw [e]
      have hs' : List.Mem s (varSlots n ++ (LibAccToLC.compF Rv ps fac f n).1) := hs
      cases Found.Pnp104.mem_app_or s _ _ hs' with
      | inl h1 =>
        rw [mem_vs s n h1]
        exact islot_le _ Gk _ K hG _ (Nat.zero_le _) True.intro (fun w hw => nomatch hw) (Nat.zero_le _)
      | inr h2 =>
        rw [Found.Pnp3332.compF_inst] at h2
        match Found.Pnp2599.mem_map' (instS n) s _ h2 with
        | ⟨s0, hs0, e0⟩ =>
          rw [e0]
          have q := Found.Pnp3388.allQ_mem _ Gk K _ hQ s0 hs0
          have hw0 := Found.Pnp3462.allS_mem n _ s0 _ hS hs0
          refine islot_le _ Gk _ K hG (instS n s0) q.1 q.2.1 ?_ ?_
          · intro w hw
            match Found.Pnp2599.mem_map' (instW n) w _ hw with
            | ⟨w0, hw1, ew⟩ =>
              rw [ew]
              exact Nat.le_trans (inst_wire n _ n w0 (Found.Pnp3462.allW_mem _ _ w0 _ hw0 hw1))
                (Nat.add_le_add_left (Nat.add_le_add_left hL _) _)
          · show (s0.2.2.map (instW n)).length <= K
            rw [Found.Pnp3088.map_len]
            exact q.2.2
  refine Nat.le_trans (Found.Pnp3090.vcL_le (vc slTy) _ _ hall) (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) 2)
  rw [Found.Pnp3334.mapL_lm, Found.Pnp3088.map_len]
  show (varSlots n ++ (LibAccToLC.compF Rv ps fac f n).1).length <= _
  rw [Found.Pnp2467.len_app, LibAccToLC.len_varSlots, Found.Pnp3332.compF_inst]
  show n + ((compRF Rv ps fac f).1.map (instS n)).length <= _
  rw [Found.Pnp3088.map_len]
  exact Nat.add_le_add_left hL _

end Found.Pnp3464

#print axioms Found.Pnp3464.iwire_le
#print axioms Found.Pnp3464.islot_le
#print axioms Found.Pnp3464.mem_vs
#print axioms Found.Pnp3464.inst_wire
#print axioms Found.Pnp3464.hTot_code
