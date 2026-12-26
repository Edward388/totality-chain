/-
  lib/acc/AccLem6.lean — T46 shared library, P vs NP cell 5' (round 596, Yu ladder Y5d). Lemma 6 of Yu: if U is an
  independent list of n linear forms with ms_i(U) >= a_i for a monotone a, and the field supplies pairwise distinct
  scalars, then for every k <= n there is an independent list U_k of k vectors in span(U) with
  ms_i(U_k) >= a_{n-k+i} (lemma6). Proof as in the original: U_{k+1} = v :: U_k, where v in span(U) avoids span(U_k)
  and every span(U_k ++ coords(S)) with |S| < a_{n-k} (the subspaces V_S); each such span misses a vector of U, since
  otherwise eliminating U_k (elim_all) leaves n - k independent vectors supported in S. The bound for lists W inside
  span(U_{k+1}) uses elimination of v (the original's dim(H ∩ U_k) >= h - 1).
    mem_app_l, mem_app_r, anyNZ_of_zero, cnt_congr, elim_all, gsOf, gs_cases, gs_in, search_out, ms_nil, lem6_step,
    lemma6
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMask
namespace LibAccLem6
set_option autoImplicit false
open DetChain
open LibAccThm5Lin (Fld scnt)
open LibAccVecSp (lcF InSp inSp_lcF inSp_trans lcF_inSp)
open LibAccEch2 (Indep)
open LibAccMS (anyNZ suppL MS suppL_span suppL_one)
open LibAccElim (memD not_in_of_indep indep_cons elim outside)
open LibAccAvoid (Gen avoid_all)
open LibAccMask (coordsM cntM masks masks_full inSp_vanish vanish_inSp suppL_le_cnt suppM cnt_supp vanish_supp)

variable {R : Type} {K : CRing R}

theorem mem_app_l {α : Type} (x : α) : ∀ (P Q : List α), x ∈ P → x ∈ P ++ Q
  | [], _, h => nomatch h
  | p :: P, Q, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail p (mem_app_l x P Q h2)

theorem mem_app_r {α : Type} (x : α) : ∀ (P Q : List α), x ∈ Q → x ∈ P ++ Q
  | [], _, h => h
  | p :: P, Q, h => List.Mem.tail p (mem_app_r x P Q h)

theorem anyNZ_of_zero (F : Fld K) (t : Nat) : ∀ W : List (Nat → R), (∀ w, w ∈ W → w t = K.zero) → anyNZ F.dz W t = false
  | [], _ => rfl
  | v :: W, h => by
    show (!F.dz (v t) || anyNZ F.dz W t) = false
    rw [h v (List.Mem.head W), F.dz_zero, anyNZ_of_zero F t W (fun w hw => h w (List.Mem.tail v hw))]; rfl

theorem cnt_congr (m m' : Nat → Bool) : ∀ M, (∀ j, j < M → m j = m' j) → cntM m M = cntM m' M
  | 0, _ => rfl
  | M + 1, h => by
    show cntM m M + cond (m M) 1 0 = cntM m' M + cond (m' M) 1 0
    rw [cnt_congr m m' M (fun j hj => h j (Nat.lt_succ_of_lt hj)), h M (Nat.lt_succ_self M)]

/-- **Eliminating a whole list P.** -/
theorem elim_all (F : Fld K) (h1 : F.dz K.one = false) (N : Nat) (Q : List (Nat → R)) :
    ∀ (P W : List (Nat → R)), Indep K N W → (∀ w, w ∈ W → InSp K N (P ++ Q) w) →
      ∃ W' : List (Nat → R), Indep K N W' ∧ (∀ w, w ∈ W' → InSp K N Q w) ∧ (∀ w, w ∈ W' → InSp K N W w) ∧
        W.length ≤ W'.length + P.length
  | [], W, hi, hW => ⟨W, hi, hW, fun w hw => InSp.gen w hw, Nat.le_refl _⟩
  | l :: P, W, hi, hW => by
    cases elim F h1 N l (P ++ Q) W hi hW with
    | inl h =>
      obtain ⟨W', a, b, c, d⟩ := elim_all F h1 N Q P W hi h
      exact ⟨W', a, b, c, Nat.le_trans d (Nat.le_succ _)⟩
    | inr hex =>
      obtain ⟨W1, hl, hi1, hsp1, hsw1⟩ := hex
      obtain ⟨W2, a, b, c, d⟩ := elim_all F h1 N Q P W1 hi1 hsp1
      refine ⟨W2, a, b, fun w hw => inSp_trans K N W W1 hsw1 w (c w hw), ?_⟩
      rw [← hl]; exact Nat.succ_le_succ d

theorem le_cancel_r (x y : Nat) : ∀ k, x + k ≤ y + k → x ≤ y
  | 0, h => h
  | k + 1, h => le_cancel_r x y k (Nat.le_of_succ_le_succ h)

/-- The spans V_S to avoid. -/
def gsOf (Uk : List (Nat → R)) (b N : Nat) : List (Nat → Bool) → List (List (Nat → R))
  | [] => []
  | m :: ms => cond (Nat.blt (cntM m N) b) ((Uk ++ coordsM K m N) :: gsOf Uk b N ms) (gsOf Uk b N ms)

theorem gs_cases (Uk : List (Nat → R)) (b N : Nat) : ∀ (ms : List (Nat → Bool)) G, G ∈ gsOf (K := K) Uk b N ms →
    ∃ m, cntM m N < b ∧ G = Uk ++ coordsM K m N
  | [], _, h => nomatch h
  | m :: ms, G, h => by
    have q : gsOf (K := K) Uk b N (m :: ms) = cond (Nat.blt (cntM m N) b) ((Uk ++ coordsM K m N) :: gsOf Uk b N ms) (gsOf Uk b N ms) := rfl
    rw [q] at h
    cases e : Nat.blt (cntM m N) b
    · rw [e] at h; exact gs_cases Uk b N ms G h
    · rw [e] at h
      cases h with
      | head => exact ⟨m, Nat.le_of_ble_eq_true e, rfl⟩
      | tail _ h2 => exact gs_cases Uk b N ms G h2

theorem gs_in (Uk : List (Nat → R)) (b N : Nat) : ∀ (ms : List (Nat → Bool)) m, m ∈ ms → cntM m N < b →
    Uk ++ coordsM K m N ∈ gsOf (K := K) Uk b N ms
  | [], _, h, _ => nomatch h
  | m' :: ms, m, h, hc => by
    have q : gsOf (K := K) Uk b N (m' :: ms) = cond (Nat.blt (cntM m' N) b) ((Uk ++ coordsM K m' N) :: gsOf Uk b N ms) (gsOf Uk b N ms) := rfl
    rw [q]
    cases h with
    | head =>
      have b' : Nat.blt (cntM m' N) b = true := Nat.ble_eq_true_of_le hc
      rw [b']; exact List.Mem.head _
    | tail _ h2 =>
      cases Nat.blt (cntM m' N) b
      · exact gs_in Uk b N ms m h2 hc
      · exact List.Mem.tail _ (gs_in Uk b N ms m h2 hc)

theorem search_out (F : Fld K) (N : Nat) (G : List (Nat → R)) : ∀ Us : List (Nat → R),
    (∀ u, u ∈ Us → InSp K N G u) ∨ ∃ u, u ∈ Us ∧ ¬ InSp K N G u
  | [] => Or.inl (fun _ h => nomatch h)
  | u :: Us => by
    cases memD F N G u with
    | inl hu =>
      cases search_out F N G Us with
      | inl h => exact Or.inl (fun v hv => by
          cases hv with
          | head => exact hu
          | tail _ h2 => exact h v h2)
      | inr h => obtain ⟨v, hv, hn⟩ := h; exact Or.inr ⟨v, List.Mem.tail u hv, hn⟩
    | inr hu => exact Or.inr ⟨u, List.Mem.head Us, hu⟩

theorem ms_nil (F : Fld K) (h1 : F.dz K.one = false) (N : Nat) (a : Nat → Nat) : MS F N a ([] : List (Nat → R)) := by
  intro W hi hW hl
  match W, hi, hW, hl with
  | [], _, _, hl => exact absurd hl (Nat.not_succ_le_zero 0)
  | w :: Ws, hi, hW, _ =>
    exact absurd (inSp_trans K N Ws [] (fun _ h => nomatch h) w (hW w (List.Mem.head Ws))) (not_in_of_indep F h1 N w Ws hi)

/-- **One step of Lemma 6.** -/
theorem lem6_step (F : Fld K) (h1 : F.dz K.one = false) (N : Nat) (e : Nat → R) (he : Gen F e) (a : Nat → Nat)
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
  obtain ⟨v, hv, hav⟩ := avoid_all F N e he U _ hwit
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
theorem lemma6 (F : Fld K) (h1 : F.dz K.one = false) (N : Nat) (e : Nat → R) (he : Gen F e) (a : Nat → Nat)
    (ha : ∀ i j, i ≤ j → a i ≤ a j) (U : List (Nat → R)) (hU : Indep K N U) (hmU : MS F N a U) :
    ∀ k s, s + k = U.length → ∃ Uk : List (Nat → R), Uk.length = k ∧ Indep K N Uk ∧ (∀ u, u ∈ Uk → InSp K N U u) ∧
      MS F N (fun i => a (s + i)) Uk
  | 0, _, _ => ⟨[], rfl, (fun _ _ i hi => absurd hi (Nat.not_lt_zero i)), (fun _ h => nomatch h), ms_nil F h1 N _⟩
  | k + 1, s, hsk => by
    have hsk' : s + 1 + k = U.length := by rw [Nat.add_right_comm]; exact hsk
    obtain ⟨Uk, hl, hi, hsp, hm⟩ := lemma6 F h1 N e he a ha U hU hmU k (s + 1) hsk'
    obtain ⟨v, hv, hiv, hmv⟩ := lem6_step F h1 N e he a ha U hU hmU s k hsk' Uk hl hi hm
    refine ⟨v :: Uk, congrArg (· + 1) hl, hiv, fun u hu => ?_, hmv⟩
    cases hu with
    | head => exact hv
    | tail _ h2 => exact hsp u h2

end LibAccLem6

#print axioms LibAccLem6.mem_app_l
#print axioms LibAccLem6.mem_app_r
#print axioms LibAccLem6.anyNZ_of_zero
#print axioms LibAccLem6.cnt_congr
#print axioms LibAccLem6.elim_all
#print axioms LibAccLem6.le_cancel_r
#print axioms LibAccLem6.gsOf
#print axioms LibAccLem6.gs_cases
#print axioms LibAccLem6.gs_in
#print axioms LibAccLem6.search_out
#print axioms LibAccLem6.ms_nil
#print axioms LibAccLem6.lem6_step
#print axioms LibAccLem6.lemma6
