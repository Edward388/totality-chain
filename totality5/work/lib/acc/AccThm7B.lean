/-
  lib/acc/AccThm7B.lean — T46 shared library, P vs NP cell 5' (round 605, Yu ladder Y6c). Yu's Lemma 6 and Theorem 7
  over a field with only finitely many distinct scalars: instead of an infinite sequence (Gen), a list cs of pairwise
  distinct scalars (Dist) whose length is at least the number of masks of Lemma 6 plus 2. avoid_allB avoids |Gs|
  proper subspaces with |Gs| + 1 distinct scalars; lemma6B, a_to_bB are Lemma 6 and the claim A(n,k-1) => B(n,k) with
  that list (proofs as in AccLem6, AccAtoB); thm7B is Theorem 7 for N variables and dimension m + 1 when
  (masks (N + m)).length + 2 <= |cs| (the dummy variable raises N, the dimension falls); ps_ne_zeroB is its k = 0 case.
  Every level of the tower of AccTower satisfies the length condition (masks_cs).
    avoid_allB, gsOf_len, lenB, lem6_stepB, lemma6B, a_to_bB, masks_le, step_kB, thm7B, ps_ne_zeroB
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTower
namespace LibAccThm7B
set_option autoImplicit false
open DetChain
open LibAccThm5Lin (Fld scnt)
open LibAccVecSp (lcF InSp inSp_lcF inSp_trans lcF_inSp)
open LibAccEch2 (Indep)
open LibAccMS (anyNZ suppL MS suppL_span suppL_one)
open LibAccElim (memD not_in_of_indep indep_cons elim outside)
open LibAccMask (coordsM cntM masks masks_full inSp_vanish vanish_inSp suppL_le_cnt suppM cnt_supp vanish_supp)
open LibAccAvoid (Dist avoid)
open LibAccLem6 (mem_app_l mem_app_r anyNZ_of_zero cnt_congr elim_all gsOf gs_cases gs_in search_out ms_nil le_cancel_r)
open LibAccSqZero (Sq sqR Dx)
open LibAccTopDeg (degLe degLe_zero)
open LibAccALMTop (lin degLe_lin)
open LibAccQG (PS lin_cube ps_change)
open LibAccHiDeg (Hi hi_any0 hi_mul hi_lin hi_PS degLe_PS low_zero)
open LibAccNormB (norm_basis NB)
open LibAccRDiv (Rd rd_split Dx_rd degLe_rd)
open LibAccBtoA (AS BS b_to_a)
open LibAccIGSum (sumL ig_sum sum_kill cut_mul)
open LibAccStep2 (indep_swap ms_le kill_tail)
open LibAccMid (mid)
open LibAccThm5Lin (zeroAt degLe_mul0)
open LibAccVecSp (inSp_trans)
open LibAccMS (IG ms_mono ker_span)
open LibAccElim (indep_cons outside)
open LibAccAtoB (mono_a arith_v arith_b arith_c arith_f deg_conv)
open LibAccThm7 (baseA baseB one_ne_zero)
open LibAccStep2 (hi_IG)
open LibAccTower (masks_mono)

variable {R : Type} {K : CRing R}

/-- **Avoiding |Gs| subspaces with |Gs| + 1 distinct scalars.** -/
theorem avoid_allB (F : Fld K) (N : Nat) (cs : List R) (hcs : Dist F cs) (U : List (Nat → R)) :
    ∀ Gs : List (List (Nat → R)), Gs.length + 1 ≤ cs.length → (∀ G, G ∈ Gs → ∃ z, InSp K N U z ∧ ¬ InSp K N G z) →
      ∃ v, InSp K N U v ∧ ∀ G, G ∈ Gs → ¬ InSp K N G v
  | [], _, _ => ⟨fun _ => K.zero, InSp.zero, fun _ h => nomatch h⟩
  | G :: Gs, hl, hw => by
    obtain ⟨v, hv, hav⟩ := avoid_allB F N cs hcs U Gs (Nat.le_trans (Nat.le_succ _) hl) (fun G' h => hw G' (List.Mem.tail G h))
    obtain ⟨z, hz, hzG⟩ := hw G (List.Mem.head Gs)
    obtain ⟨c, _, hc⟩ := avoid F N v z (G :: Gs) cs hcs hl (fun G' h => by
        cases h with
        | head => exact Or.inr hzG
        | tail _ h2 => exact Or.inl (hav G' h2))
    exact ⟨_, InSp.add _ _ hv (InSp.smul c z hz), hc⟩

theorem gsOf_len (Uk : List (Nat → R)) (b N : Nat) : ∀ ms : List (Nat → Bool), (gsOf (K := K) Uk b N ms).length ≤ ms.length
  | [] => Nat.le_refl 0
  | m :: ms => by
    show (cond (Nat.blt (cntM m N) b) ((Uk ++ coordsM K m N) :: gsOf Uk b N ms) (gsOf Uk b N ms)).length ≤ ms.length + 1
    cases Nat.blt (cntM m N) b
    · exact Nat.le_succ_of_le (gsOf_len Uk b N ms)
    · exact Nat.succ_le_succ (gsOf_len Uk b N ms)

theorem lenB (Uk : List (Nat → R)) (b N : Nat) (cs : List R) (hcl : (masks N).length + 2 ≤ cs.length) :
    (Uk :: gsOf (K := K) Uk b N (masks N)).length + 1 ≤ cs.length :=
  Nat.le_trans (Nat.add_le_add_right (gsOf_len Uk b N (masks N)) 2) hcl

theorem lem6_stepB (F : Fld K) (h1 : F.dz K.one = false) (N : Nat) (cs : List R) (hcs : Dist F cs)
    (hcl : (masks N).length + 2 ≤ cs.length) (a : Nat → Nat)
    (ha : ∀ i j, i ≤ j → a i ≤ a j) (U : List (Nat → R)) (hU : Indep K N U) (hmU : MS F N a U)
    (s k : Nat) (hsk : s + 1 + k = U.length) (Uk : List (Nat → R)) (hl : Uk.length = k) (hi : Indep K N Uk)
    (hm : MS F N (fun i => a (s + 1 + i)) Uk) :
    ∃ v, InSp K N U v ∧ Indep K N (v :: Uk) ∧ MS F N (fun i => a (s + i)) (v :: Uk) := by
  let b := a (s + 1)
  have hwit : ∀ G, G ∈ Uk :: gsOf (K := K) Uk b N (masks N) → ∃ z, InSp K N U z ∧ ¬ InSp K N G z := by
    intro G hG
    cases hG with
    | head =>
      obtain ⟨u, hu, hn⟩ := outside F h1 N U Uk hU (by
        rw [hl, ← hsk, Nat.add_right_comm s 1 k]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.succ_le_succ (Nat.le_add_left k s)))
      exact ⟨u, InSp.gen u hu, hn⟩
    | tail _ h2 =>
      obtain ⟨m, hc, hG⟩ := gs_cases Uk b N (masks N) G h2
      cases search_out F N G U with
      | inr h => obtain ⟨u, hu, hn⟩ := h; exact ⟨u, InSp.gen u hu, hn⟩
      | inl hall =>
        exfalso
        rw [hG] at hall
        obtain ⟨W', hi', hq, hw, hle⟩ := elim_all F h1 N (coordsM K m N) Uk U hU hall
        rw [hl, ← hsk] at hle
        have hlen : s + 1 ≤ W'.length := by
          have q : s + 1 + k ≤ W'.length + k := hle
          exact le_cancel_r (s + 1) W'.length k q
        have h3 := hmU W' hi' (fun w hw2 => inSp_trans K N U U (fun x hx => InSp.gen x hx) w (hw w hw2))
          (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le s)) hlen)
        have h4 : suppL F.dz W' N ≤ cntM m N := suppL_le_cnt F.dz W' m N (fun t ht hz => by
          cases em : m t
          · rw [anyNZ_of_zero F t W' (fun w hw2 => inSp_vanish F N m w (hq w hw2) t ht em)] at hz
            exact Bool.noConfusion hz
          · rfl)
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans (ha _ _ hlen) (Nat.le_trans h3 h4)) hc)
  obtain ⟨v, hv, hav⟩ := avoid_allB F N cs hcs U _ (lenB Uk b N cs hcl) hwit
  have hvk : ¬ InSp K N Uk v := hav Uk (List.Mem.head _)
  refine ⟨v, hv, indep_cons F N v Uk hi hvk, ?_⟩
  -- the support bound
  have big : ∀ w, InSp K N (v :: Uk) w → ¬ InSp K N Uk w → b ≤ scnt F.dz w N := by
    intro w hw hn
    obtain ⟨c, hc⟩ := inSp_lcF K N (v :: Uk) w hw
    cases ec : F.dz (c 0)
    · cases Nat.lt_or_ge (scnt F.dz w N) b with
      | inr h => exact h
      | inl hlt =>
        exfalso
        obtain ⟨m', hm', hag⟩ := masks_full N (suppM F.dz w)
        have hcnt : cntM m' N < b := by
          rw [cnt_congr m' (suppM F.dz w) N hag, cnt_supp]; exact hlt
        apply hav _ (List.Mem.tail _ (gs_in Uk b N (masks N) m' hm' hcnt))
        have hwq : InSp K N (Uk ++ coordsM K m' N) w := inSp_trans K N _ (coordsM K m' N)
          (fun x hx => InSp.gen x (mem_app_r x Uk _ hx)) w (vanish_inSp N m' w (fun t ht hz => by
            rw [hag t ht] at hz; exact vanish_supp F w t hz))
        have hpq : InSp K N (Uk ++ coordsM K m' N) (lcF K Uk (fun i => c (i + 1))) :=
          inSp_trans K N _ Uk (fun x hx => InSp.gen x (mem_app_l x Uk _ hx)) _ (lcF_inSp K N Uk _)
        refine InSp.congr _ _ (InSp.smul (F.inv (c 0)) _ (InSp.add _ _ hwq (InSp.smul (K.neg K.one) _ hpq))) (fun t ht => ?_)
        have q : w t = K.add (K.mul (c 0) (v t)) (lcF K Uk (fun i => c (i + 1)) t) := hc t ht
        show K.mul (F.inv (c 0)) (K.add (w t) (K.mul (K.neg K.one) (lcF K Uk (fun i => c (i + 1)) t))) = v t
        rw [q]
        have e3 : K.mul (F.inv (c 0)) (K.add (K.add (K.mul (c 0) (v t)) (lcF K Uk (fun i => c (i + 1)) t))
            (K.mul (K.neg K.one) (lcF K Uk (fun i => c (i + 1)) t))) = K.mul (K.mul (F.inv (c 0)) (c 0)) (v t) := by lib_ring
        rw [e3, F.hinv _ ec]; lib_ring
    · exfalso; apply hn
      refine InSp.congr _ _ (lcF_inSp K N Uk (fun i => c (i + 1))) (fun t ht => ?_)
      have q : w t = K.add (K.mul (c 0) (v t)) (lcF K Uk (fun i => c (i + 1)) t) := hc t ht
      rw [q, F.hz _ ec]; lib_ring
  intro W hiW hW hlW
  match W, hiW, hW, hlW with
  | [], _, _, hl0 => exact absurd hl0 (Nat.not_succ_le_zero 0)
  | [w], hiW, hW, _ =>
    show a (s + 1) ≤ suppL F.dz [w] N
    rw [suppL_one]
    cases memD F N Uk w with
    | inl hin =>
      have q := hm [w] hiW (fun x hx => by
        cases hx with
        | head => exact hin
        | tail _ h3 => exact nomatch h3) (Nat.le_refl 1)
      rw [suppL_one] at q
      exact Nat.le_trans (ha _ _ (Nat.le_succ _)) q
    | inr hn => exact big w (hW w (List.Mem.head [])) hn
  | w1 :: w2 :: Ws, hiW, hW, _ =>
    cases elim F h1 N v Uk (w1 :: w2 :: Ws) hiW hW with
    | inl hall =>
      have q := hm _ hiW hall (Nat.succ_le_succ (Nat.zero_le _))
      refine Nat.le_trans (ha _ _ ?_) q
      show s + (Ws.length + 2) ≤ s + 1 + (Ws.length + 2)
      rw [Nat.add_right_comm s 1]; exact Nat.le_succ _
    | inr hex =>
      obtain ⟨W', hl', hi', hsp', hsw'⟩ := hex
      have hl2 : W'.length = Ws.length + 1 := Nat.succ.inj hl'
      have q := hm W' hi' hsp' (by rw [hl2]; exact Nat.succ_le_succ (Nat.zero_le _))
      have q2 := suppL_span F N (w1 :: w2 :: Ws) W' hsw'
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans q q2)
      show a (s + (Ws.length + 2)) = a (s + 1 + W'.length)
      rw [hl2, Nat.add_assoc s 1]
      exact congrArg a (congrArg (s + ·) (Nat.add_comm (Ws.length + 1) 1 ▸ rfl))

/-- **Lemma 6 of Yu.** -/
theorem lemma6B (F : Fld K) (h1 : F.dz K.one = false) (N : Nat) (cs : List R) (hcs : Dist F cs)
    (hcl : (masks N).length + 2 ≤ cs.length) (a : Nat → Nat)
    (ha : ∀ i j, i ≤ j → a i ≤ a j) (U : List (Nat → R)) (hU : Indep K N U) (hmU : MS F N a U) :
    ∀ k s, s + k = U.length → ∃ Uk : List (Nat → R), Uk.length = k ∧ Indep K N Uk ∧ (∀ u, u ∈ Uk → InSp K N U u) ∧
      MS F N (fun i => a (s + i)) Uk
  | 0, _, _ => ⟨[], rfl, (fun _ _ i hi => absurd hi (Nat.not_lt_zero i)), (fun _ h => nomatch h), ms_nil F h1 N _⟩
  | k + 1, s, hsk => by
    have hsk' : s + 1 + k = U.length := by rw [Nat.add_right_comm]; exact hsk
    obtain ⟨Uk, hl, hi, hsp, hm⟩ := lemma6B F h1 N cs hcs hcl a ha U hU hmU k (s + 1) hsk'
    obtain ⟨v, hv, hiv, hmv⟩ := lem6_stepB F h1 N cs hcs hcl a ha U hU hmU s k hsk' Uk hl hi hm
    refine ⟨v :: Uk, congrArg (· + 1) hl, hiv, fun u hu => ?_, hmv⟩
    cases hu with
    | head => exact hv
    | tail _ h2 => exact hsp u h2


/-- **Claim: A(n, k-1) implies B(n, k)** (with the induction hypotheses for n - 1). -/
theorem a_to_bB (F : Fld K) (h1 : F.dz K.one = false) (N m k : Nat) (cs : List R) (hcs : Dist F cs)
    (hcl : (masks N).length + 2 ≤ cs.length)
    (hB2 : BS F N m (k + 2)) (hA1 : AS F N m (k + 1)) (hA0 : AS F (N + 1) m k)
    (hAp : ∀ k', k = k' + 1 → AS F N (m + 1) k') : BS F N (m + 1) k := by
  intro U hl hi hm f hf hk
  let A := sqR K N
  -- Lemma 6
  obtain ⟨V, hVl, hVi, hVsp, hVm⟩ := lemma6B F h1 N cs hcs hcl _ (mono_a k) U hi hm (m + 1) 1
    (by rw [hl]; exact Nat.add_comm 1 (m + 1))
  have hVm' : MS F N (fun i => 4 * i + 1 + 2 * k) V := ms_le F N _ _ V hVm (arith_v k)
  -- normalize V at x
  obtain ⟨x, V', hx, hl'', hnb, hi', hsp1, _⟩ := norm_basis F h1 N V (by rw [hVl]; exact Nat.le_add_left 1 m) hVi
  cases V' with
  | nil => exact hnb.elim
  | cons w0 Vs =>
    have hw : w0 x = K.one := hnb.1
    have hV : ∀ v, v ∈ Vs → v x = K.zero := hnb.2
    have hVsl : Vs.length = m := Nat.succ.inj (hl''.trans hVl)
    have hspU : ∀ v, v ∈ w0 :: Vs → InSp K N U v := fun v hv => inSp_trans K N U V hVsp v (hsp1 v hv)
    -- choose u_n outside span(V')
    obtain ⟨u, huU, hnot⟩ := outside F h1 N U (w0 :: Vs) hi
      (by rw [hl]; show Vs.length + 1 < m + 1 + 1; rw [hVsl]; exact Nat.lt_succ_self _)
    let un : Nat → R := fun j => K.add (u j) (K.neg (K.mul (u x) (w0 j)))
    have hun : un x = K.zero := by
      show K.add (u x) (K.neg (K.mul (u x) (w0 x))) = K.zero
      rw [hw]; lib_ring
    have hw0V : InSp K N (w0 :: Vs) w0 := InSp.gen w0 (List.Mem.head Vs)
    have hnot' : ¬ InSp K N (w0 :: Vs) un := fun h => hnot (InSp.congr _ _
      (InSp.add un (fun j => K.mul (u x) (w0 j)) h (InSp.smul (u x) w0 hw0V))
      (fun j _ => by show K.add (K.add (u j) (K.neg (K.mul (u x) (w0 j)))) (K.mul (u x) (w0 j)) = u j; lib_ring))
    have hunU : InSp K N U un := InSp.congr _ _
      (InSp.add u (fun j => K.mul (K.neg (u x)) (w0 j)) (InSp.gen u huU) (InSp.smul (K.neg (u x)) w0 (hspU w0 (List.Mem.head Vs))))
      (fun j _ => by show K.add (u j) (K.mul (K.neg (u x)) (w0 j)) = K.add (u j) (K.neg (K.mul (u x) (w0 j))); lib_ring)
    have hiW : Indep K N (w0 :: un :: Vs) := indep_swap N un w0 Vs (indep_cons F N un (w0 :: Vs) hi' hnot')
    have hWsp : ∀ v, v ∈ w0 :: un :: Vs → InSp K N U v := by
      intro v hv
      cases hv with
      | head => exact hspU w0 (List.Mem.head Vs)
      | tail _ h =>
        cases h with
        | head => exact hunU
        | tail _ h2 => exact hspU v (List.Mem.tail w0 h2)
    have hmW : MS F N (fun i => 4 * i - 3 + 2 * k) (w0 :: un :: Vs) := ms_mono F N _ U _ hm hWsp
    have hmV' : MS F N (fun i => 4 * i + 1 + 2 * k) (w0 :: Vs) := ms_mono F N _ V _ hVm' hsp1
    have hmVs : MS F N (fun i => 4 * i + 1 + 2 * k) Vs := ms_mono F N _ _ Vs hmV' (fun v hv => InSp.gen v (List.Mem.tail w0 hv))
    have hkU : ∀ v, InSp K N U v → A.mul f (lin K v N) = A.zero := ker_span N U f hk
    have hlV : (w0 :: Vs).length = m + 1 := congrArg (· + 1) hVsl
    -- B(n-1, k+2) on V'
    have hfB : degLe K N f (2 * m + (k + 2)) := by
      have q : 2 * (m + 1) + k = 2 * m + (k + 2) := (Nat.add_assoc (2 * m) 2 k).trans (congrArg (2 * m + ·) (Nat.add_comm 2 k))
      rw [← q]; exact hf
    obtain ⟨g0, hg0⟩ := hB2 (w0 :: Vs) hlV hi' (ms_le F N _ _ _ hmV' (arith_b k)) f hfB
      (fun v hv => hkU v (hspU v hv))
    -- cut g0 to degree k, then make it free of x
    have hfk : degLe K N f (k + 2 * (w0 :: Vs).length) := by
      rw [hlV, Nat.add_comm]; exact hf
    obtain ⟨hft, htd⟩ := cut_mul N f g0 (PS K N (w0 :: Vs)) k _ (hi_PS K N _) (degLe_PS K N _) hfk hg0
    have hcubeV : A.mul (lin K w0 N) (PS K N (w0 :: Vs)) = A.zero := by
      show A.mul (lin K w0 N) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (PS K N Vs)) = A.zero
      rw [show A.mul (lin K w0 N) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (PS K N Vs))
          = A.mul (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (lin K w0 N)) (PS K N Vs) by lib_ring, lin_cube K F w0 N]
      show A.mul A.zero (PS K N Vs) = A.zero; lib_ring
    have hfg : f = A.mul (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) (PS K N (w0 :: Vs)) := by
      have q := rd_split N x hx w0 hw (LibAccHiDeg.tr K N k g0)
      rw [hft]
      conv => lhs; rw [q]
      rw [show A.mul (A.add (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) (A.mul (Dx K N x (LibAccHiDeg.tr K N k g0)) (lin K w0 N))) (PS K N (w0 :: Vs))
          = A.add (A.mul (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) (PS K N (w0 :: Vs)))
              (A.mul (Dx K N x (LibAccHiDeg.tr K N k g0)) (A.mul (lin K w0 N) (PS K N (w0 :: Vs)))) by lib_ring, hcubeV]
      lib_ring
    -- A(n-1, k+1) on V'
    have hgun : A.mul (A.mul (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) (lin K un N)) (PS K N (w0 :: Vs)) = A.zero := by
      rw [show A.mul (A.mul (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) (lin K un N)) (PS K N (w0 :: Vs))
          = A.mul (A.mul (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) (PS K N (w0 :: Vs))) (lin K un N) by lib_ring, ← hfg]
      exact hkU un hunU
    have hgd : degLe K N (Rd K N x w0 (LibAccHiDeg.tr K N k g0)) k := degLe_rd N x w0 _ k htd
    have hIgu := hA1 (w0 :: Vs) hlV hi' (ms_le F N _ _ _ hmV' (arith_c k)) _
      (degLe_mul0 K N _ _ k 1 hgd (degLe_lin K un N)) hgun
    -- the middle step
    have hIg := mid F N m k hA0 hAp x hx w0 hw un hun Vs hV hVsl hiW hmW hmVs _ (Dx_rd N x hx w0 hw _) hgd hIgu
    -- f = h u_n PS(V')
    obtain ⟨b, hb⟩ := ig_sum N _ _ hIg
    let Q := A.mul (lin K un N) (PS K N (w0 :: Vs))
    have hfQ : f = A.mul (b 1) Q := by
      rw [hfg, hb]
      show A.mul (A.add (A.mul (b 0) (lin K w0 N)) (A.add (A.mul (b 1) (lin K un N)) (sumL K N (fun i => b (i + 2)) Vs))) (PS K N (w0 :: Vs)) = _
      have k2 : A.mul (sumL K N (fun i => b (i + 2)) Vs) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (PS K N Vs)) = A.zero :=
        sum_kill N _ Vs _ (kill_tail F N Vs _)
      have k2' : A.mul (sumL K N (fun i => b (i + 2)) Vs) (PS K N (w0 :: Vs)) = A.zero := k2
      rw [show A.mul (A.add (A.mul (b 0) (lin K w0 N)) (A.add (A.mul (b 1) (lin K un N)) (sumL K N (fun i => b (i + 2)) Vs))) (PS K N (w0 :: Vs))
          = A.add (A.add (A.mul (b 0) (A.mul (lin K w0 N) (PS K N (w0 :: Vs)))) (A.mul (b 1) Q))
              (A.mul (sumL K N (fun i => b (i + 2)) Vs) (PS K N (w0 :: Vs))) by lib_ring, hcubeV, k2']
      lib_ring
    have hQh : Hi K N Q (1 + 2 * (w0 :: Vs).length) := hi_mul K N _ _ 1 _ (hi_lin K un N) (hi_PS K N _)
    have hQd : degLe K N Q (1 + 2 * (w0 :: Vs).length) := degLe_mul0 K N _ _ 1 _ (degLe_lin K un N) (degLe_PS K N _)
    have hM : 1 + 2 * (w0 :: Vs).length = 2 * (m + 1) + 1 := by rw [hlV]; exact Nat.add_comm 1 _
    cases k with
    | zero =>
      have hfz : f = A.zero := by
        apply low_zero K N f (2 * (m + 1) + 0) hf
        have q := hi_mul K N (b 1) Q 0 _ (hi_any0 K N (b 1)) hQh
        rw [hM, Nat.zero_add] at q
        rw [hfQ]; exact q
      exact ⟨A.zero, by rw [hfz]; lib_ring⟩
    | succ k' =>
      have hfM : degLe K N f (k' + (1 + 2 * (w0 :: Vs).length)) := by
        rw [hM, deg_conv]; exact hf
      obtain ⟨hft2, htd2⟩ := cut_mul N f (b 1) Q k' _ hQh hQd hfM hfQ
      have hzW : A.mul (LibAccHiDeg.tr K N k' (b 1)) (PS K N (w0 :: un :: Vs)) = A.zero := by
        show A.mul (LibAccHiDeg.tr K N k' (b 1)) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (A.mul (A.mul (lin K un N) (lin K un N)) (PS K N Vs))) = A.zero
        have q := hkU un hunU
        rw [hft2] at q
        rw [show A.mul (LibAccHiDeg.tr K N k' (b 1)) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (A.mul (A.mul (lin K un N) (lin K un N)) (PS K N Vs)))
            = A.mul (A.mul (LibAccHiDeg.tr K N k' (b 1)) (A.mul (lin K un N) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (PS K N Vs)))) (lin K un N) by lib_ring]
        exact q
      have hIh := hAp k' rfl (w0 :: un :: Vs) (by show Vs.length + 1 + 1 = m + 1 + 1; rw [hVsl]) hiW
        (ms_le F N _ _ _ hmW (arith_f k')) _ htd2 hzW
      obtain ⟨d, hd⟩ := ig_sum N _ _ hIh
      obtain ⟨c, hc⟩ := ps_change K F N U (w0 :: un :: Vs) (by rw [hl]; show Vs.length + 1 + 1 = m + 1 + 1; rw [hVsl]) hWsp
      refine ⟨A.mul (d 1) c, ?_⟩
      have k3 : A.mul (sumL K N (fun i => d (i + 2)) Vs) (A.mul (A.mul (lin K un N) (A.mul (lin K w0 N) (lin K w0 N))) (PS K N Vs)) = A.zero :=
        sum_kill N _ Vs _ (kill_tail F N Vs _)
      have k4 : A.mul (A.mul (lin K w0 N) (lin K w0 N)) (lin K w0 N) = A.zero := lin_cube K F w0 N
      rw [hft2, hd]
      show A.mul (A.add (A.mul (d 0) (lin K w0 N)) (A.add (A.mul (d 1) (lin K un N)) (sumL K N (fun i => d (i + 2)) Vs)))
        (A.mul (lin K un N) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (PS K N Vs))) = A.mul (A.mul (d 1) c) (PS K N U)
      have hPW : PS K N (w0 :: un :: Vs) = A.mul (A.mul (lin K w0 N) (lin K w0 N)) (A.mul (A.mul (lin K un N) (lin K un N)) (PS K N Vs)) := rfl
      rw [show A.mul (A.mul (d 1) c) (PS K N U) = A.mul (d 1) (A.mul c (PS K N U)) by lib_ring, ← hc, hPW]
      rw [show A.mul (A.add (A.mul (d 0) (lin K w0 N)) (A.add (A.mul (d 1) (lin K un N)) (sumL K N (fun i => d (i + 2)) Vs)))
          (A.mul (lin K un N) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (PS K N Vs)))
          = A.add (A.add (A.mul (A.mul (d 0) (A.mul (lin K un N) (PS K N Vs))) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (lin K w0 N)))
              (A.mul (d 1) (A.mul (A.mul (lin K w0 N) (lin K w0 N)) (A.mul (A.mul (lin K un N) (lin K un N)) (PS K N Vs)))))
              (A.mul (sumL K N (fun i => d (i + 2)) Vs) (A.mul (A.mul (lin K un N) (A.mul (lin K w0 N) (lin K w0 N))) (PS K N Vs))) by lib_ring,
        k4, k3]
      lib_ring


theorem masks_le (N : Nat) : ∀ d, (masks N).length ≤ (masks (N + d)).length
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (masks_le N d) (masks_mono (N + d))

/-- The chain in k for dimension m + 2, with a finite list of distinct scalars. -/
theorem step_kB (F : Fld K) (h1 : F.dz K.one = false) (cs : List R) (hcs : Dist F cs) (m : Nat)
    (hT : ∀ N, (masks (N + m)).length + 2 ≤ cs.length → ∀ k, AS F N m k ∧ BS F N m k) (N : Nat)
    (hN : (masks (N + (m + 1))).length + 2 ≤ cs.length) : ∀ k, AS F N (m + 1) k ∧ BS F N (m + 1) k := by
  have hT0 := hT N (Nat.le_trans (Nat.add_le_add_right (masks_mono (N + m)) 2) hN)
  have hT1 := hT (N + 1) (by rw [Nat.succ_add]; exact hN)
  have hcl : (masks N).length + 2 ≤ cs.length := Nat.le_trans (Nat.add_le_add_right (masks_le N (m + 1)) 2) hN
  intro k
  induction k with
  | zero =>
    have hB : BS F N (m + 1) 0 := a_to_bB F h1 N m 0 cs hcs hcl (hT0 2).2 (hT0 1).1 (hT1 0).1 (fun _ h => nomatch h)
    exact ⟨b_to_a F h1 N m 0 hB (hT0 0).1, hB⟩
  | succ k ih =>
    have hB : BS F N (m + 1) (k + 1) := a_to_bB F h1 N m (k + 1) cs hcs hcl (hT0 (k + 3)).2 (hT0 (k + 2)).1 (hT1 (k + 1)).1
      (fun _ h => (Nat.succ.inj h) ▸ ih.1)
    exact ⟨b_to_a F h1 N m (k + 1) hB (hT0 (k + 1)).1, hB⟩

/-- **Yu's Theorem 7 with finitely many distinct scalars.** -/
theorem thm7B (F : Fld K) (h1 : F.dz K.one = false) (cs : List R) (hcs : Dist F cs) :
    ∀ m N, (masks (N + m)).length + 2 ≤ cs.length → ∀ k, AS F N m k ∧ BS F N m k
  | 0, N, _, k => ⟨baseA F N k, baseB F N k⟩
  | m + 1, N, hN, k => step_kB F h1 cs hcs m (fun N' hN' => thm7B F h1 cs hcs m N' hN') N hN k

/-- **The product of squares is not zero** (Theorem 7 (A), k = 0). -/
theorem ps_ne_zeroB (F : Fld K) (h1 : F.dz K.one = false) (cs : List R) (hcs : Dist F cs) (N m : Nat)
    (hN : (masks (N + m)).length + 2 ≤ cs.length)
    (U : List (Nat → R)) (hl : U.length = m + 1) (hi : Indep K N U) (hm : MS F N (fun i => 4 * i - 2) U) :
    PS K N U ≠ (sqR K N).zero := by
  intro hz
  have hd1 : degLe K N (sqR K N).one 0 := by
    rw [LibAccALMTop.one_eq0]; exact LibAccALMTop.degLe_cst K K.one N
  have hI := (thm7B F h1 cs hcs m N hN 0).1 U hl hi hm (sqR K N).one hd1 (by
    rw [hz]; let A := sqR K N; show A.mul A.one A.zero = A.zero; lib_ring)
  exact one_ne_zero F h1 N (low_zero K N _ 0 hd1 (hi_IG N U _ hI))

end LibAccThm7B

#print axioms LibAccThm7B.avoid_allB
#print axioms LibAccThm7B.gsOf_len
#print axioms LibAccThm7B.lenB
#print axioms LibAccThm7B.lem6_stepB
#print axioms LibAccThm7B.lemma6B
#print axioms LibAccThm7B.a_to_bB
#print axioms LibAccThm7B.masks_le
#print axioms LibAccThm7B.step_kB
#print axioms LibAccThm7B.thm7B
#print axioms LibAccThm7B.ps_ne_zeroB
