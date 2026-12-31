/-
  T330 piece 3430. found/Pnp3430 -- chain 3, step 18t-11h-20x(c3d): the MOD gate branch on a capped stack.
  On a stack of at most Ls entries, all within the caps CapV T G B K Sc Kw D, the MOD gate branch c4 of the dispatch
  term of the slot compiler has value bound W at a token whose argument m has a certificate row (the m-th row of the
  table) of at most A entries bounded by G, when the output caps (T', B', A + 1 slots more, one wire, depth one more)
  have code bound at most c, (Ls + 1)(2c + 2) + 2 is at most W, and the numbers the MOD step computes (times, slot
  counts, entries of the row and of the prime list) are at most M with 3(6M + 2) + 2 at most W (cr_mod).
    * cr_mod.
  CIC dependence: none.
-/
import found.Pnp3428
import found.Pnp3418
namespace Found.Pnp3430
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren)
open Found.Pnp3001 (VB)
open Found.Pnp3023 (topS restS)
open Found.Pnp3025 (TokT Ops cS c4 envS)
open Found.Pnp3306 (wk2 agree_wk2)
open Found.Pnp3310 (nthG)
open Found.Pnp3332 (WR SR)
open Found.Pnp3334 (encSR)
open Found.Pnp3336 (crTy encC crOps modT ksT mapL_len)
open Found.Pnp3383 (GKle wB)
open Found.Pnp3402 (CapV)
open Found.Pnp3426 (vb_c4)
open Found.Pnp3427 (top_cap rest_mem rest_len out_code den_c4g)
open Found.Pnp3428 (capB cap_le acc_code cr_dflt)
open LibAccToLC (tMain)

variable {G : List Ty}

/-- **the MOD gate branch on a capped stack.** -/
theorem cr_mod (R : Tm G .nat) (psL : Tm G (.list .nat)) (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G)
    (T G1 B K Sc Kw D c Ls W : Nat) (acc : List (Ty.D crTy)) (tok : Nat × Nat) (tl : List (Nat × Nat))
    (hG : 3 <= G1) (hst : forall v, List.Mem v acc -> CapV T G1 B K Sc Kw D v) (hlen : acc.length <= Ls)
    (hc : capB T G1 B K Sc Kw D <= c) (hcW : c <= W) (hW : (Ls + 1) * (2 * c + 2) + 2 <= W)
    (T' B' M A : Nat)
    (hk : forall ke : Nat × Nat, List.Mem ke (nthG [] (den tab r) tok.2) -> ke.1 + 1 <= G1 /\ ke.2 <= G1) (hA : (nthG [] (den tab r) tok.2).length <= A)
    (hT : T <= T') (hT1 : Nat.succ (den R r) * D + (den psL r).length + 1 <= T') (hT2 : tMain (den R r) (D + 1) <= T')
    (hKw : Kw <= K) (hAK : A <= K) (hB : B <= B') (hSA : Sc + A <= B')
    (hcm : capB T' G1 B' K (Sc + (A + 1)) 1 (D + 1) <= c)
    (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W) (hR : VB W R r) (hps : VB W psL r) (htab : VB W tab r)
    (htok : (cV (vc TokT tok)).length <= W)
    (hn : (cV (vc (.list (.prod .nat .nat)) ([] : Ty.D (.list (.prod .nat .nat))))).length <= W)
    (hRM : Nat.succ (den R r) <= M) (hDM : Nat.succ D <= M) (hmM : Nat.succ (den R r) * Nat.succ D <= M)
    (hScM : Sc + A <= M) (hGM : G1 <= M) (hTM : Nat.succ (den R r) * D + (den psL r).length + 1 <= M)
    (bps : forall y : Nat, List.Mem y (den psL r) -> Nat.le y M) (bl : Nat.le (Nat.succ (den psL r).length) M) :
    VB W (c4 (crOps R psL tab)) (envS r acc tok tl) := by
  have htop := top_cap R psL tab r T G1 B K Sc Kw D acc hst
  have hcap := Found.Pnp3421.mod_cap T T' G1 B B' K K Sc Kw D A R psL tab r tok.2 _ htop hk hA hT hT1 hT2
    (Nat.le_refl K) hKw hAK hB hSA
  have hx := Nat.le_trans (cap_le T' G1 B' K (Sc + (A + 1)) 1 (D + 1) hG _ hcap) hcm
  have hvt := Nat.le_trans (Nat.le_trans (cap_le T G1 B K Sc Kw D hG _ htop) hc) hcW
  have ⟨S, Wl, d, e, hS, _, hd⟩ := htop
  have eK : den (ksT tab) (Env.cons (t := crTy) (encC S Wl d) (Env.cons (t := .nat) tok.2 r)) = (nthG [] (den tab r) tok.2) :=
    congrArg (fun t => nthG [] t tok.2) (den_ren tab _ r _ (agree_wk2 (a := crTy) (b := .nat) r _ tok.2))
  have eL : (encC S Wl d).1.length = S.length := mapL_len encSR S
  have lS : (encC S Wl d).1.length <= Sc := Nat.le_trans (Nat.le_of_eq eL) hS.2.2
  have lK : (den (ksT tab) (Env.cons (t := crTy) (encC S Wl d) (Env.cons (t := .nat) tok.2 r))).length <= A := Nat.le_trans (Nat.le_of_eq (congrArg List.length eK)) hA
  have hRd : Nat.succ (den R r) * d <= Nat.succ (den R r) * D := Nat.mul_le_mul_left (Nat.succ (den R r)) hd
  have hop : VB W (modT R psL tab) (Env.cons (t := crTy) (topS (den (crOps R psL tab).opDflt r) acc) (Env.cons (t := .nat) tok.2 r)) := by
    refine Eq.mpr (congrArg (fun u => VB W (modT R psL tab) (Env.cons (t := crTy) u (Env.cons (t := .nat) tok.2 r))) e) ?_
    refine Found.Pnp3418.vb_modT W M h8 h3 R psL tab r (encC S Wl d) tok.2 hR hps htab
      (Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .nat) tok) htok) hn
      (Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc crTy x)).length) e.symm)) hvt)
      hRM (Nat.le_trans (Nat.succ_le_succ hd) hDM)
      (Nat.le_trans (Nat.mul_le_mul_left (Nat.succ (den R r)) (Nat.succ_le_succ hd)) hmM)
      (Nat.le_trans hRd (Nat.le_trans (Nat.mul_le_mul_left (Nat.succ (den R r)) (Nat.le_succ D)) hmM))
      (Nat.le_trans lS (Nat.le_trans (Nat.le_add_right Sc A) hScM))
      (Nat.le_trans lK (Nat.le_trans (Nat.le_add_left A Sc) hScM))
      (Nat.le_trans (Nat.add_le_add lS lK) hScM)
      (fun ke hke => ?_) bps bl ?_
    · have hm' : List.Mem ke (nthG [] (den tab r) tok.2) := Eq.mp (congrArg (fun l => List.Mem ke l) eK) hke
      have hke' := hk ke hm'
      exact ⟨Nat.le_trans (Nat.add_le_add hRd (Nat.succ_le_succ (Found.Pnp3388.idx_le ke.1 (den psL r)))) hTM,
        Nat.le_trans hke'.1 hGM, Nat.le_trans hke'.2 hGM⟩
    · exact Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc crTy x)).length)
        (congrArg (fun u => den (modT R psL tab) (Env.cons (t := crTy) u (Env.cons (t := .nat) tok.2 r))) e.symm)))
        (Nat.le_trans hx hcW)
  refine vb_c4 W (crOps R psL tab) r acc tok tl ?_
    (acc_code T G1 B K Sc Kw D c Ls W acc hG hst hlen hc hW) htok (cr_dflt R psL tab r T G1 B K Sc Kw D c W hG hc hcW) hop
  exact Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc (.list crTy) x)).length)
    (den_c4g (crOps R psL tab) r acc tok tl)))
    (Nat.le_trans (out_code crTy c Ls _ (restS acc) hx
      (fun a ha => Nat.le_trans (cap_le T G1 B K Sc Kw D hG a (hst a (rest_mem a acc ha))) hc)
      (Nat.le_trans (rest_len acc) hlen)) hW)

end Found.Pnp3430

#print axioms Found.Pnp3430.cr_mod
