/-
  lib/acc/AccF3Par.lean — T46 shared library, P vs NP cell 5' (round 236, route (ii)): **the Smolensky inequality for
  parity**. If an AF formula f whose MOD gates have modulus 3 (ModP3), with OR/AND fan-in ≤ K, computes the parity of
  ell bits, then for every t ≥ 1 and c with ell + 1 ≤ c + c there is E with
      3^t · E ≤ 2^ell · szA f    and    2^ell ≤ E + nm ell (c + (t + t)^(depth f))          (par3_bound)
  (E = number of inputs where the F_3 approximation errs; nm ell D = number of monomials of degree < D). Proof: on the
  list S of inputs where the approximation is right (cube filtered, duplicate-free, |S| + E = 2^ell) the polynomial
  1 + approximation agrees with the ±1 parity modulo 3 (par_cong), so smol_count bounds |S|.
    parX, par_cong, filterB, mem_filterB, len_filterB, memB_or, ndB_app, mem_consLB, ndB_consL, ndB_cube, ndB_filter,
    allLen_mem, xor_false, par3_bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF3RS

namespace LibAccF3Par
open Found.Pnp815 LibAccModOrQ LibAccYBasis LibAccYDeg LibAccYSplit LibAccResid3 LibAccYCoef LibAccSmolCount LibAccF3Deg
  LibAccF3Gate LibAccF3Ap LibAccF3RS LibAccEwAF2 LibAccEwAF3 LibAccSmallBias LibAccRSCount LibAccEwSplit

/-- parity of a bit list. -/
def parX : List Bool → Bool
  | [] => false
  | b :: u => xor b (parX u)

/-- **The ±1 parity is 1 + [parity] modulo 3.** -/
theorem par_cong : ∀ y : List Bool, Cong (parL y) (1 + i3 (parX y))
  | [] => ⟨-(0 : Int), by show (1 : Int) - (1 + 0) = 3 * -0; rfl⟩
  | b :: u => by
    show Cong (yv b * parL u) (1 + i3 (xor b (parX u)))
    refine cong_trans (cong_mulL (yv b) (par_cong u)) ?_
    cases b <;> cases parX u
    · exact cong_refl _
    · exact cong_refl _
    · exact ⟨-1, by show (-1 : Int) * (1 + 0) - (1 + 1) = 3 * -1; rfl⟩
    · exact ⟨-1, by show (-1 : Int) * (1 + 1) - (1 + 0) = 3 * -1; rfl⟩

def filterB (p : List Bool → Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | a :: l => cond (p a) (a :: filterB p l) (filterB p l)

theorem mem_filterB (p : List Bool → Bool) : ∀ (l : List (List Bool)) (x : List Bool), x ∈ filterB p l →
    p x = true ∧ x ∈ l
  | [], _, h => nomatch h
  | a :: l, x, h => by
    cases hp : p a with
    | false =>
      have h' : x ∈ filterB p l := by
        have e : filterB p (a :: l) = filterB p l := by show cond (p a) _ _ = _; rw [hp]; rfl
        rw [← e]; exact h
      exact ⟨(mem_filterB p l x h').1, List.Mem.tail _ (mem_filterB p l x h').2⟩
    | true =>
      have e : filterB p (a :: l) = a :: filterB p l := by show cond (p a) _ _ = _; rw [hp]; rfl
      rw [e] at h
      match h with
      | List.Mem.head _ => exact ⟨hp, List.Mem.head _⟩
      | List.Mem.tail _ h' => exact ⟨(mem_filterB p l x h').1, List.Mem.tail _ (mem_filterB p l x h').2⟩

theorem len_filterB (p : List Bool → Bool) : ∀ l : List (List Bool),
    (filterB p l).length + sumS (fun y => ib (!(p y))) l = l.length
  | [] => rfl
  | a :: l => by
    have ih := len_filterB p l
    cases hp : p a with
    | false =>
      have e : filterB p (a :: l) = filterB p l := by show cond (p a) _ _ = _; rw [hp]; rfl
      show (filterB p (a :: l)).length + (ib (!(p a)) + sumS (fun y => ib (!(p y))) l) = l.length + 1
      rw [e, hp]
      show (filterB p l).length + (1 + sumS (fun y => ib (!(p y))) l) = l.length + 1
      rw [← ih]; generalize (filterB p l).length = A; generalize sumS (fun y => ib (!(p y))) l = B; lib_nat
    | true =>
      have e : filterB p (a :: l) = a :: filterB p l := by show cond (p a) _ _ = _; rw [hp]; rfl
      show (filterB p (a :: l)).length + (ib (!(p a)) + sumS (fun y => ib (!(p y))) l) = l.length + 1
      rw [e, hp]
      show (filterB p l).length + 1 + (0 + sumS (fun y => ib (!(p y))) l) = l.length + 1
      rw [← ih]; generalize (filterB p l).length = A; generalize sumS (fun y => ib (!(p y))) l = B; lib_nat

theorem memB_or : ∀ (A B : List (List Bool)) (u : List Bool), u ∈ A ++ B → u ∈ A ∨ u ∈ B
  | [], _, _, h => Or.inr h
  | _ :: _, _, _, List.Mem.head _ => Or.inl (List.Mem.head _)
  | _ :: A, B, u, List.Mem.tail _ h => match memB_or A B u h with
    | Or.inl h1 => Or.inl (List.Mem.tail _ h1)
    | Or.inr h2 => Or.inr h2

theorem ndB_app : ∀ (A B : List (List Bool)), NdB A → NdB B → (∀ u, u ∈ A → u ∈ B → False) → NdB (A ++ B)
  | [], _, _, hB, _ => hB
  | v :: A, B, hA, hB, hd => ⟨fun h => match memB_or A B v h with
      | Or.inl h1 => hA.1 h1
      | Or.inr h2 => hd v (List.Mem.head _) h2,
    ndB_app A B hA.2 hB (fun u hu hb => hd u (List.Mem.tail _ hu) hb)⟩

theorem mem_consLB (b : Bool) : ∀ (l : List (List Bool)) (u : List Bool), u ∈ consL b l → ∃ a, a ∈ l ∧ u = b :: a
  | [], _, h => nomatch h
  | a :: _, _, List.Mem.head _ => ⟨a, List.Mem.head _, rfl⟩
  | _ :: l, u, List.Mem.tail _ h => match mem_consLB b l u h with
    | ⟨a', h1, h2⟩ => ⟨a', List.Mem.tail _ h1, h2⟩

theorem ndB_consL (b : Bool) : ∀ l : List (List Bool), NdB l → NdB (consL b l)
  | [], _ => trivial
  | a :: l, h => ⟨fun hm => match mem_consLB b l _ hm with
      | ⟨w, h1, h2⟩ => h.1 (by have e : a = w := congrArg List.tail h2; rw [e]; exact h1), ndB_consL b l h.2⟩

theorem ndB_cube : ∀ ell, NdB (cube ell)
  | 0 => ⟨(fun h => nomatch h), trivial⟩
  | ell + 1 => ndB_app _ _ (ndB_consL false _ (ndB_cube ell)) (ndB_consL true _ (ndB_cube ell)) (fun u h1 h2 => by
      obtain ⟨_, _, e1⟩ := mem_consLB false _ u h1
      obtain ⟨_, _, e2⟩ := mem_consLB true _ u h2
      have e := congrArg (fun l => List.headD l false) (e1.symm.trans e2)
      exact Bool.noConfusion e)

theorem ndB_filter (p : List Bool → Bool) : ∀ l : List (List Bool), NdB l → NdB (filterB p l)
  | [], _ => trivial
  | a :: l, h => by
    cases hp : p a with
    | false =>
      have e : filterB p (a :: l) = filterB p l := by show cond (p a) _ _ = _; rw [hp]; rfl
      rw [e]; exact ndB_filter p l h.2
    | true =>
      have e : filterB p (a :: l) = a :: filterB p l := by show cond (p a) _ _ = _; rw [hp]; rfl
      rw [e]; exact ⟨fun hm => h.1 (mem_filterB p l a hm).2, ndB_filter p l h.2⟩

theorem allLen_mem (ell : Nat) : ∀ (l : List (List Bool)) (x : List Bool), LibAccEwHit.AllLen ell l → x ∈ l →
    x.length = ell
  | _ :: _, _, h, List.Mem.head _ => h.1
  | _ :: l, x, h, List.Mem.tail _ hx => allLen_mem ell l x h.2 hx

theorem xor_false {a b : Bool} (h : (!(xor a b)) = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rfl

/-- **The Smolensky inequality for parity over F_3.** -/
theorem par3_bound (ell K t c : Nat) (ht : 1 ≤ t) (hc : ell + 1 ≤ c + c) (f : AF) (hm : ModP3 f) (hK : FanK K f)
    (hf : ∀ y : List Bool, y.length = ell → evA (asgB y) f = parX y) :
    ∃ E, 3 ^ t * E ≤ 2 ^ ell * szA f ∧ 2 ^ ell ≤ E + nm ell (c + (t + t) ^ dpA f) := by
  obtain ⟨τ, _, hdeg, herr⟩ := rs_f3 ell K t ht f hm hK
  refine ⟨errCnt3 ell f τ, herr, ?_⟩
  generalize hD : (t + t) ^ dpA f = D at hdeg
  have h1 : DegT ell D (fun y => 1 + i3 (apA3 τ f y)) :=
    degT_add (degT_eqd (Nat.zero_add D) (degT_mono (degT_const ell 1) D)) hdeg
  obtain ⟨P, dP, cP⟩ := h1
  let good : List Bool → Bool := fun y => !(xor (apA3 τ f y) (evA (asgB y) f))
  have hS := ndB_filter good _ (ndB_cube ell)
  have hl : ∀ x, x ∈ filterB good (cube ell) → x.length = ell := fun x hx =>
    allLen_mem ell _ x (LibAccEwAvg.all_cube ell) (mem_filterB good _ x hx).2
  have hcg : ∀ x, x ∈ filterB good (cube ell) → Cong (evL ell P x) (parL x) := fun x hx => by
    have hg := (mem_filterB good _ x hx).1
    have hx := hl x hx
    have e : apA3 τ f x = parX x := (xor_false hg).trans (hf x hx)
    refine cong_trans (cP x hx) ?_
    show Cong (1 + i3 (apA3 τ f x)) (parL x)
    rw [e]; exact cong_symm (par_cong x)
  have hcnt := smol_count ell c c (D + 1) (c + D) hc (Nat.le_add_right c D)
    (Nat.le_of_eq (by lib_nat)) P dP _ hS hl hcg
  have hlen := len_filterB good (cube ell)
  rw [LibAccEwAvg.len_cube] at hlen
  have e2 : sumS (fun y => ib (!(good y))) (cube ell) = errCnt3 ell f τ :=
    LibAccFqRounds.sumS_congr (fun y => by show ib (!(!(xor _ _))) = ib (xor _ _); rw [Bool.not_not]) _
  rw [e2] at hlen
  rw [← hlen]
  refine Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_le_add_left hcnt _)

end LibAccF3Par

#print axioms LibAccF3Par.par_cong
#print axioms LibAccF3Par.mem_filterB
#print axioms LibAccF3Par.len_filterB
#print axioms LibAccF3Par.memB_or
#print axioms LibAccF3Par.ndB_app
#print axioms LibAccF3Par.mem_consLB
#print axioms LibAccF3Par.ndB_consL
#print axioms LibAccF3Par.ndB_cube
#print axioms LibAccF3Par.ndB_filter
#print axioms LibAccF3Par.allLen_mem
#print axioms LibAccF3Par.xor_false
#print axioms LibAccF3Par.par3_bound
