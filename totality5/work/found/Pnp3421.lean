/-
  T330 piece 3421. found/Pnp3421 -- chain 3, step 18t-11h-20x(b5b): the caps of the MOD gate step.
  The MOD gate step modT R psL tab, applied to a fold value within the caps CapV T G B K Sc Kw D and a certificate row
  ks = nthG [] tab m of length at most A whose entries are bounded by G, gives a value within the caps
  CapV T' G B' K' (Sc + (A + 1)) 1 (D + 1), when T, the piece time (R + 1) D + |ps| + 1 and the main time
  (R + 1)(D + 1) are at most T', K, Kw and A are at most K', and B and Sc + A are at most B' (mod_cap).
    * pw_idx, pieces_w, allQ_mono2, mod_cap.
  CIC dependence: none.
-/
import found.Pnp3420
import found.Pnp3378
import found.Pnp3380
namespace Found.Pnp3421
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3310 (nthG)
open Found.Pnp3332 (WR SR piecesR pwiresR)
open Found.Pnp3336 (crTy encC modT)
open Found.Pnp3383 (GKle)
open Found.Pnp3388 (allQ)
open Found.Pnp3402 (CapV CapW CapS)
open LibAccLayerC (GK)
open LibAccToLC (tMain nPieces)

variable {G : List Ty}

/-- the wires of the main slot point below s + c. -/
theorem pw_idx : forall (c s : Nat) (w : WR), List.Mem w (pwiresR s c) -> w.1.1 <= s + c
  | 0, _, _, h => by cases h
  | c + 1, s, w, h => by
    cases h with
    | head => exact Nat.le_add_right s (c + 1)
    | tail _ h' => exact Nat.le_trans (pw_idx c (s + 1) w h') (Nat.le_of_eq (Nat.succ_add s c))

/-- every piece slot has the wires ws. -/
theorem pieces_w (R : Nat) (ps : List Nat) (h : Nat) (ws : List WR) : forall (ks : List (Nat × Nat)) (s : SR),
    List.Mem s (piecesR R ps h ws ks) -> s.2.2 = ws
  | [], _, hm => by cases hm
  | _ :: ks, s, hm => by
    cases hm with
    | head => rfl
    | tail _ h' => exact pieces_w R ps h ws ks s h'

theorem allQ_mono2 (T T' G1 K K' : Nat) (hT : T <= T') (hK : K <= K') : forall a : List SR, allQ T G1 K a -> allQ T' G1 K' a
  | [], _ => True.intro
  | _ :: a, h => ⟨⟨Nat.le_trans h.1.1 hT, h.1.2.1, Nat.le_trans h.1.2.2 hK⟩, allQ_mono2 T T' G1 K K' hT hK a h.2⟩

/-- **the caps of the MOD gate step.** -/
theorem mod_cap (T T' G1 B B' K K' Sc Kw D A : Nat) (R : Tm G .nat) (psL : Tm G (.list .nat))
    (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G) (m : Ty.D .nat) (v : Ty.D crTy)
    (h : CapV T G1 B K Sc Kw D v)
    (hk : forall ke : Nat × Nat, List.Mem ke (nthG [] (den tab r) m) -> ke.1 + 1 <= G1 /\ ke.2 <= G1) (hA : (nthG [] (den tab r) m).length <= A)
    (hT : T <= T') (hT1 : Nat.succ (den R r) * D + (den psL r).length + 1 <= T') (hT2 : tMain (den R r) (D + 1) <= T')
    (hK : K <= K') (hKw : Kw <= K') (hAK : A <= K') (hB : B <= B') (hSA : Sc + A <= B') :
    CapV T' G1 B' K' (Sc + (A + 1)) 1 (D + 1) (den (modT R psL tab) (Env.cons v (Env.cons m r))) := by
  have ⟨S, W, d, e, hS, hW, hd⟩ := h
  rw [e, Found.Pnp3336.den_modT R psL tab r m S W d]
  have hS1 := hS.1
  have hS2 := hS.2.1
  have hS3 := hS.2.2
  have eN := Found.Pnp3380.npl (nthG [] (den tab r) m)
  have ht : tMain (den R r) (d + 1) <= T' :=
    Nat.le_trans (Nat.mul_le_mul_left (Nat.succ (den R r)) (Nat.succ_le_succ hd)) hT2
  have htp : Nat.succ (den R r) * d + (den psL r).length + 1 <= T' :=
    Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_right (Nat.mul_le_mul_left (Nat.succ (den R r)) hd) _)) hT1
  have hnp : nPieces (nthG [] (den tab r) m) <= A := Nat.le_trans (Nat.le_of_eq eN) hA
  have hidx : S.length + nPieces (nthG [] (den tab r) m) <= B' := Nat.le_trans (Nat.add_le_add hS3 hnp) hSA
  have qP : allQ T' G1 K' (piecesR (den R r) (den psL r) (d + 1) W (nthG [] (den tab r) m)) :=
    Found.Pnp3388.allQ_pieces (den R r) (den psL r) T' G1 K' d W htp (Nat.le_trans hW.2 hKw) (nthG [] (den tab r) m) hk
  have qM : allQ T' G1 K' [(tMain (den R r) (d + 1), (GK.orK, pwiresR S.length (nPieces (nthG [] (den tab r) m))))] :=
    ⟨⟨ht, True.intro, Nat.le_trans (Nat.le_of_eq (Found.Pnp3388.len_pwR S.length (nPieces (nthG [] (den tab r) m)))) (Nat.le_trans hnp hAK)⟩, True.intro⟩
  refine ⟨_, _, d + 1, rfl,
    ⟨Found.Pnp3388.allQ_app T' G1 K' S _ (allQ_mono2 T T' G1 K K' hT hK S hS1)
      (Found.Pnp3388.allQ_app T' G1 K' _ _ qP qM), fun s hs w hw => ?_, ?_⟩, ⟨fun w hw => ?_, Nat.le_refl 1⟩,
    Nat.succ_le_succ hd⟩
  · cases Found.Pnp3420.mem_app_or s S _ hs with
    | inl a => exact Nat.le_trans (hS2 s a w hw) hB
    | inr a =>
      cases Found.Pnp3420.mem_app_or s _ _ a with
      | inl b =>
        have ew := pieces_w (den R r) (den psL r) (d + 1) W (nthG [] (den tab r) m) s b
        rw [ew] at hw
        exact Nat.le_trans (hW.1 w hw) hB
      | inr b =>
        cases b with
        | head => exact Nat.le_trans (pw_idx (nPieces (nthG [] (den tab r) m)) S.length w hw) hidx
        | tail _ b' => cases b'
  · rw [Found.Pnp2467.len_app, Found.Pnp2467.len_app]
    exact Nat.add_le_add hS3 (Nat.succ_le_succ (Nat.le_trans
      (Nat.le_of_eq (Found.Pnp3378.len_piecesR (den R r) (den psL r) (d + 1) W (nthG [] (den tab r) m))) hA))
  · cases hw with
    | head => exact hidx
    | tail _ a' => cases a'

end Found.Pnp3421

#print axioms Found.Pnp3421.pw_idx
#print axioms Found.Pnp3421.pieces_w
#print axioms Found.Pnp3421.allQ_mono2
#print axioms Found.Pnp3421.mod_cap
