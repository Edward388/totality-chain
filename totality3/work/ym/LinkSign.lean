/-
  ym/LinkSign — T45, CL1-a3: the change of sign U → −U of one link in the SU(2) theory.
    odd_su2      the Haar integral of SU(2) vanishes on monomials of odd degree
    integN_flip  **the product Haar integral does not change when all coordinates of one link change sign**
    w_flip       w_p gets one factor −1 for every occurrence of the link in p
    tl_flip      **the twisted partition functions do not change when the signs of all plaquettes at one link change** (YL of ym/TwistBox)
    tl_flips     the same for any list of links: only the class of the signs modulo coboundaries matters
  Lean 4 core only, no axioms.
-/
import ym.TwistBox
import ym.LinkEmb
import ym.PlaqIdx
import stmt.clay.HaarOKSU2

namespace LinkSign

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP PlaqAlg PlaqEv PlaqRefl WilsonMatch PlaqW

/-! ## parity -/

def bx (a b : Bool) : Bool := cond a (!b) b

/-- odd -/
def od : Nat → Bool
  | 0 => false
  | n + 1 => !(od n)

theorem od_add (a : Nat) : ∀ b, od (a + b) = bx (od a) (od b)
  | 0 => by
    show od a = bx (od a) false
    cases od a <;> rfl
  | b + 1 => by
    show (!(od (a + b))) = bx (od a) (!(od b))
    rw [od_add a b]
    cases od a <;> cases od b <;> rfl

theorem ev_od : ∀ n, evenB n = true → od n = false
  | 0, _ => rfl
  | 1, h => Bool.noConfusion h
  | n + 2, h => by
    show (!(!(od n))) = false
    rw [ev_od n h]
    rfl

/-- the sign of a parity -/
def sgB (b : Bool) : Q := cond b (ratR.neg ratR.one) ratR.one

theorem sg_not : ∀ b, sgB (!b) = ratR.mul (ratR.neg ratR.one) (sgB b)
  | true => by
    show ratR.one = ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one)
    lib_ring
  | false => by
    show ratR.neg ratR.one = ratR.mul (ratR.neg ratR.one) ratR.one
    lib_ring

/-! ## the Haar integral of SU(2) on odd monomials -/

theorem len_app {A : Type} : ∀ l m : List A, (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | a :: l, m => by
    show (l ++ m).length + 1 = l.length + 1 + m.length
    rw [len_app l m, Nat.add_right_comm]

/-- zero coefficient, or a monomial in the variables 0, 1, 2, 3 of the given parity -/
def Pr (s : Bool) (t : Q × List Nat) : Prop := t.1 = ratR.zero ∨ ((∀ v, v ∈ t.2 → v < 4) ∧ od t.2.length = s)

def PA (s : Bool) (p : MP) : Prop := ∀ t, t ∈ p → Pr s t

theorem pr_mul (s s' : Bool) (t t' : Q × List Nat) (h : Pr s t) (h' : Pr s' t') : Pr (bx s s') (mulQ t.1 t'.1, t.2 ++ t'.2) := by
  cases h with
  | inl z =>
    refine Or.inl ?_
    show ratR.mul t.1 t'.1 = ratR.zero
    rw [z]
    generalize t'.1 = x
    lib_ring
  | inr a =>
    cases h' with
    | inl z =>
      refine Or.inl ?_
      show ratR.mul t.1 t'.1 = ratR.zero
      rw [z]
      generalize t.1 = x
      lib_ring
    | inr b =>
      refine Or.inr ⟨fun v hv => ?_, ?_⟩
      · cases TimeShift.mem_app_or v _ _ hv with
        | inl k => exact a.1 v k
        | inr k => exact b.1 v k
      · show od (t.2 ++ t'.2).length = _
        rw [len_app, od_add, a.2, b.2]

theorem mem_scale (c : Q) (m : List Nat) : ∀ (q : MP) (t : Q × List Nat), t ∈ mpScale c m q → ∃ u, u ∈ q ∧ t = (mulQ c u.1, m ++ u.2)
  | [], _, h => nomatch h
  | u :: q, t, h => by
    cases h with
    | head => exact ⟨u, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨w, hw, e⟩ := mem_scale c m q t h'
      exact ⟨w, List.Mem.tail _ hw, e⟩

theorem pa_scale (s s' : Bool) (c : Q) (m : List Nat) (q : MP) (h : Pr s (c, m)) (hq : PA s' q) : PA (bx s s') (mpScale c m q) := fun t ht => by
  obtain ⟨u, hu, e⟩ := mem_scale c m q t ht
  rw [e]
  exact pr_mul s s' (c, m) u h (hq u hu)

theorem pa_mul (s s' : Bool) (q : MP) (hq : PA s' q) : ∀ p : MP, PA s p → PA (bx s s') (mpMul p q)
  | [], _ => fun _ h => nomatch h
  | (c, m) :: r, hp => fun t ht => by
    cases TimeShift.mem_app_or t _ _ ht with
    | inl k => exact pa_scale s s' c m q (hp _ (List.Mem.head _)) hq t k
    | inr k => exact pa_mul s s' q hq r (fun t h => hp t (List.Mem.tail _ h)) t k

theorem pa_V (i : Nat) (hi : i < 4) : PA true (mpV i) := fun t h => by
  cases h with
  | head => exact Or.inr ⟨fun v hv => by
      cases hv with
      | head => exact hi
      | tail _ k => exact (nomatch k), rfl⟩
  | tail _ k => exact nomatch k

theorem pa_neg (p : MP) (h : PA true p) : PA true (mpNeg p) :=
  pa_scale false true (negQ oneQ) [] p (Or.inr ⟨fun _ k => (nomatch k), rfl⟩) h

theorem pa_cond (s b : Bool) (p q : MP) (hp : PA s p) (hq : PA s q) : PA s (cond b p q) := by
  cases b with
  | true => exact hp
  | false => exact hq

theorem pa_quat (v : Nat) : PA true (quatSub v) :=
  pa_cond _ _ _ _ (pa_V 0 (by decide)) (pa_cond _ _ _ _ (pa_V 1 (by decide)) (pa_cond _ _ _ _ (pa_V 2 (by decide))
    (pa_cond _ _ _ _ (pa_V 3 (by decide)) (pa_cond _ _ _ _ (pa_neg _ (pa_V 2 (by decide))) (pa_cond _ _ _ _ (pa_V 3 (by decide))
      (pa_cond _ _ _ _ (pa_V 0 (by decide)) (pa_cond _ _ _ _ (pa_neg _ (pa_V 1 (by decide))) (fun t h => by
        cases h with
        | head => exact Or.inl rfl
        | tail _ k => exact nomatch k))))))))

theorem pa_mono : ∀ m : List Nat, PA (od m.length) (substMono quatSub m)
  | [] => fun t h => by
    cases h with
    | head => exact Or.inr ⟨fun _ k => (nomatch k), rfl⟩
    | tail _ k => exact nomatch k
  | v :: m => pa_mul true (od m.length) _ (pa_mono m) _ (pa_quat v)

theorem par_cnt : ∀ m : List Nat, (∀ v, v ∈ m → v < 4) → od m.length = bx (od (cntN 0 m)) (bx (od (cntN 1 m)) (bx (od (cntN 2 m)) (od (cntN 3 m))))
  | [], _ => rfl
  | v :: m, h => by
    have ih := par_cnt m (fun w hw => h w (List.Mem.tail _ hw))
    have hv := h v (List.Mem.head _)
    show (!(od m.length)) = bx (od (cond (Nat.beq v 0) 1 0 + cntN 0 m)) (bx (od (cond (Nat.beq v 1) 1 0 + cntN 1 m))
      (bx (od (cond (Nat.beq v 2) 1 0 + cntN 2 m)) (od (cond (Nat.beq v 3) 1 0 + cntN 3 m))))
    rw [od_add, od_add, od_add, od_add, ih]
    generalize od (cntN 0 m) = a
    generalize od (cntN 1 m) = b
    generalize od (cntN 2 m) = c
    generalize od (cntN 3 m) = d
    match v, hv with
    | 0, _ => cases a <;> cases b <;> cases c <;> cases d <;> rfl
    | 1, _ => cases a <;> cases b <;> cases c <;> cases d <;> rfl
    | 2, _ => cases a <;> cases b <;> cases c <;> cases d <;> rfl
    | 3, _ => cases a <;> cases b <;> cases c <;> cases d <;> rfl
    | n + 4, k => exact absurd k (Nat.not_lt_of_le (Nat.le_add_left 4 n))

theorem and_t : ∀ a b : Bool, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

theorem momS3_odd (e0 e1 e2 e3 : Nat) (h : bx (od e0) (bx (od e1) (bx (od e2) (od e3))) = true) : momS3 e0 e1 e2 e3 = ratR.zero := by
  cases e : (evenB e0 && evenB e1 && evenB e2 && evenB e3) with
  | false =>
    unfold momS3
    rw [e]
    exact if_neg (fun q => Bool.noConfusion q)
  | true =>
    obtain ⟨a, a3⟩ := and_t _ _ e
    obtain ⟨b, a2⟩ := and_t _ _ a
    obtain ⟨a0, a1⟩ := and_t _ _ b
    rw [ev_od _ a0, ev_od _ a1, ev_od _ a2, ev_od _ a3] at h
    exact Bool.noConfusion h

theorem momP_odd : ∀ p : MP, PA true p → momP p = ratR.zero
  | [], _ => rfl
  | (c, m) :: r, h => by
    show ratR.add (ratR.mul c (momMono m)) (momP r) = ratR.zero
    rw [momP_odd r (fun t k => h t (List.Mem.tail _ k))]
    have e : ratR.mul c (momMono m) = ratR.zero := by
      cases h _ (List.Mem.head _) with
      | inl z =>
        have z' : c = ratR.zero := z
        rw [z']
        generalize momMono m = x
        lib_ring
      | inr a =>
        have q : momMono m = ratR.zero := momS3_odd _ _ _ _ ((par_cnt m a.1).symm.trans a.2)
        rw [q]
        lib_ring
    rw [e]
    lib_ring

/-- **the Haar integral of SU(2) vanishes on odd monomials** -/
theorem odd_su2 (m : List Nat) (h : od m.length = true) : haarSU2 [(oneQ, m)] = ratR.zero := by
  refine momP_odd _ (fun t ht => ?_)
  cases TimeShift.mem_app_or t (mpScale oneQ [] (substMono quatSub m)) [] ht with
  | inl k =>
    have p := pa_scale false (od m.length) oneQ [] _ (Or.inr ⟨fun _ k => (nomatch k), rfl⟩) (pa_mono m) t k
    rw [h] at p
    exact p
  | inr k => exact nomatch k

/-! ## the sign of one block of variables -/

/-- −1 on the variables of block l, 1 elsewhere -/
def sv (B l v : Nat) : Q := sgB (RevBlock.inB B l v)

theorem fct (p : Nat → Bool) (a : Nat) (l : List Nat) (h : p a = true) : List.filter p (a :: l) = a :: List.filter p l := by
  show (match p a with | true => a :: List.filter p l | false => List.filter p l) = _
  rw [h]

theorem fcf (p : Nat → Bool) (a : Nat) (l : List Nat) (h : p a = false) : List.filter p (a :: l) = List.filter p l := by
  show (match p a with | true => a :: List.filter p l | false => List.filter p l) = _
  rw [h]

theorem ev_sv (B l : Nat) : ∀ m : List Nat, evMono (sv B l) m = sgB (od (blockPart B l m).length)
  | [] => rfl
  | v :: m => by
    show ratR.mul (sv B l v) (evMono (sv B l) m) = sgB (od (List.map _ (List.filter (RevBlock.inB B l) (v :: m))).length)
    rw [ev_sv B l m]
    cases e : RevBlock.inB B l v with
    | true =>
      rw [fct _ _ _ e]
      show _ = sgB (!(od (blockPart B l m).length))
      rw [sg_not]
      unfold sv
      rw [e]
      rfl
    | false =>
      rw [fcf _ _ _ e]
      show _ = sgB (od (blockPart B l m).length)
      unfold sv
      rw [e]
      show ratR.mul ratR.one _ = _
      lib_ring

/-- the polynomial with the sign of block l changed -/
def flipP (B l : Nat) (F : MP) : MP := F.map (fun t => (mulQ (evMono (sv B l) t.2) t.1, t.2))

theorem mono_mul (ρ s : Nat → Q) : ∀ m : List Nat, evMono (fun v => ratR.mul (s v) (ρ v)) m = ratR.mul (evMono s m) (evMono ρ m)
  | [] => by
    show ratR.one = ratR.mul ratR.one ratR.one
    lib_ring
  | v :: m => by
    show ratR.mul (ratR.mul (s v) (ρ v)) (evMono (fun v => ratR.mul (s v) (ρ v)) m) = ratR.mul (ratR.mul (s v) (evMono s m)) (ratR.mul (ρ v) (evMono ρ m))
    rw [mono_mul ρ s m]
    lib_ring

theorem ev_flipP (ρ : Nat → Q) (B l : Nat) : ∀ F : MP, evP ρ (flipP B l F) = evP (fun v => ratR.mul (sv B l v) (ρ v)) F
  | [] => rfl
  | (c, m) :: r => by
    show ratR.add (ratR.mul (ratR.mul (evMono (sv B l) m) c) (evMono ρ m)) (evP ρ (flipP B l r)) =
      ratR.add (ratR.mul c (evMono (fun v => ratR.mul (sv B l v) (ρ v)) m)) (evP (fun v => ratR.mul (sv B l v) (ρ v)) r)
    rw [ev_flipP ρ B l r, mono_mul]
    generalize evP (fun v => ratR.mul (sv B l v) (ρ v)) r = x
    generalize evMono (sv B l) m = y
    generalize evMono ρ m = z
    lib_ring

theorem prodB_zero (f : Nat → Q) (l : Nat) (h : f l = ratR.zero) : ∀ n, l < n → prodB f 0 n = ratR.zero
  | 0, k => absurd k (Nat.not_lt_zero l)
  | n + 1, k => by
    rw [prodB_snoc, Nat.zero_add]
    show ratR.mul (prodB f 0 n) (f n) = ratR.zero
    cases Nat.lt_or_ge l n with
    | inl g =>
      rw [prodB_zero f l h n g]
      generalize f n = x
      lib_ring
    | inr g =>
      rw [← Nat.le_antisymm (Nat.le_of_lt_succ k) g, h]
      generalize prodB f 0 l = x
      lib_ring

section
variable (G : GG) (h : MP → Q)

/-- **the product Haar integral does not change when one link changes sign**, if h vanishes on odd monomials -/
theorem integN_flip (hodd : ∀ m : List Nat, od m.length = true → h [(oneQ, m)] = ratR.zero) (n l : Nat) (hl : l < n) :
    ∀ F : MP, integN G h n (flipP (2 * G.N * G.N) l F) = integN G h n F
  | [] => rfl
  | (c, m) :: r => by
    show ratR.add (ratR.mul (ratR.mul (evMono (sv (2 * G.N * G.N) l) m) c) (integMonoN G h n m)) (integN G h n (flipP (2 * G.N * G.N) l r)) =
      ratR.add (ratR.mul c (integMonoN G h n m)) (integN G h n r)
    rw [integN_flip hodd n l hl r, ev_sv]
    cases e : od (blockPart (2 * G.N * G.N) l m).length with
    | false =>
      show ratR.add (ratR.mul (ratR.mul ratR.one c) _) _ = _
      generalize integMonoN G h n m = x
      generalize integN G h n r = y
      lib_ring
    | true =>
      have z : integMonoN G h n m = ratR.zero := by
        unfold integMonoN
        rw [foldr_prodB]
        exact prodB_zero _ l (hodd _ e) n hl
      rw [z]
      generalize integN G h n r = y
      generalize sgB true = x
      lib_ring

end

/-! ## the plaquette variable -/

/-- a rational multiple of a matrix -/
def smC (c : Q) (A : CQ) : CQ := fun i j => (ratR.mul c (A i j).1, ratR.mul c (A i j).2)

theorem qMul_sm (N : Nat) (x y : Q) (X X' Y Y' : CQ) (hX : ∀ i j, X i j = smC x X' i j) (hY : ∀ i j, Y i j = smC y Y' i j) (i j : Nat) :
    qMul N X Y i j = smC (ratR.mul x y) (qMul N X' Y') i j := by
  refine MatEval.pair_eq ?_ ?_
  · show sQ N _ = ratR.mul (ratR.mul x y) (sQ N _)
    rw [← sQ_mul]
    refine sQ_ext N _ _ (fun k => ?_)
    show ratR.add (ratR.mul (X i k).1 (Y k j).1) (ratR.neg (ratR.mul (X i k).2 (Y k j).2)) = _
    rw [hX, hY]
    show ratR.add (ratR.mul (ratR.mul x (X' i k).1) (ratR.mul y (Y' k j).1)) (ratR.neg (ratR.mul (ratR.mul x (X' i k).2) (ratR.mul y (Y' k j).2))) = _
    generalize (X' i k).1 = a
    generalize (X' i k).2 = b
    generalize (Y' k j).1 = c
    generalize (Y' k j).2 = d
    lib_ring
  · show sQ N _ = ratR.mul (ratR.mul x y) (sQ N _)
    rw [← sQ_mul]
    refine sQ_ext N _ _ (fun k => ?_)
    show ratR.add (ratR.mul (X i k).1 (Y k j).2) (ratR.mul (X i k).2 (Y k j).1) = _
    rw [hX, hY]
    show ratR.add (ratR.mul (ratR.mul x (X' i k).1) (ratR.mul y (Y' k j).2)) (ratR.mul (ratR.mul x (X' i k).2) (ratR.mul y (Y' k j).1)) = _
    generalize (X' i k).1 = a
    generalize (X' i k).2 = b
    generalize (Y' k j).1 = c
    generalize (Y' k j).2 = d
    lib_ring

theorem qStar_sm (x : Q) (X : CQ) (i j : Nat) : qStar (smC x X) i j = smC x (qStar X) i j := by
  refine MatEval.pair_eq rfl ?_
  show ratR.neg (ratR.mul x (X j i).2) = ratR.mul x (ratR.neg (X j i).2)
  generalize (X j i).2 = a
  lib_ring

theorem plaqQ_sm (N : Nat) (a b c d : Q) (A B C D : CQ) (i j : Nat) :
    plaqQ N (smC a A) (smC b B) (smC c C) (smC d D) i j = smC (ratR.mul (ratR.mul (ratR.mul a b) c) d) (plaqQ N A B C D) i j :=
  qMul_sm N _ d _ _ _ _ (qMul_sm N _ c _ _ _ _ (qMul_sm N a b _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)) (qStar_sm c C)) (qStar_sm d D) i j

/-- the sign of link a when link l is flipped -/
def σl (l a : Nat) : Q := sgB (Nat.beq l a)

theorem lk_flip (N l : Nat) (ρ : Nat → Q) (a i j : Nat) (hi : i < N) (hj : j < N) :
    evCM (fun v => ratR.mul (sv (2 * N * N) l v) (ρ v)) (cmVar N (a * (2 * N * N))) i j = smC (σl l a) (evCM ρ (cmVar N (a * (2 * N * N)))) i j := by
  have m : ∀ r, r < 2 * N * N → sv (2 * N * N) l (a * (2 * N * N) + r) = σl l a := fun r hr => by
    unfold sv σl
    rw [RevBlock.inB_dec _ _ _ _ hr]
  show _ = (ratR.mul _ (evCM ρ (cmVar N (a * (2 * N * N))) i j).1, ratR.mul _ (evCM ρ (cmVar N (a * (2 * N * N))) i j).2)
  rw [MatEval.ev_cmVar, MatEval.ev_cmVar, m _ (MatEval.coord_lt0 N i j hi hj), Nat.add_assoc, m _ (MatEval.coord_lt1 N i j hi hj)]

/-- the sign of the plaquette (a,b,c,d) -/
def σp (l : Nat) (q : Nat × Nat × Nat × Nat) : Q := ratR.mul (ratR.mul (ratR.mul (σl l q.1) (σl l q.2.1)) (σl l q.2.2.1)) (σl l q.2.2.2)

/-- **the plaquette variable with one flipped link** -/
theorem w_flip (N : Nat) (hN : 0 < N) (l : Nat) (ρ : Nat → Q) (q : Nat × Nat × Nat × Nat) :
    evP (fun v => ratR.mul (sv (2 * N * N) l v) (ρ v)) (wM N q.1 q.2.1 q.2.2.1 q.2.2.2) = ratR.mul (σp l q) (evP ρ (wM N q.1 q.2.1 q.2.2.1 q.2.2.2)) := by
  rw [wM_ev N hN _ q, wM_ev N hN ρ q]
  have e0 : ∀ ρ : Nat → Q, evP ρ (rq N q) = rtr N (plaqQ N (evCM ρ (cmVar N (q.1 * (2 * N * N)))) (evCM ρ (cmVar N (q.2.1 * (2 * N * N))))
      (evCM ρ (cmVar N (q.2.2.1 * (2 * N * N)))) (evCM ρ (cmVar N (q.2.2.2 * (2 * N * N))))) := fun ρ => by
    show evP ρ (reTr N (plaqCM N (cmVar N (q.1 * (2 * N * N))) (cmVar N (q.2.1 * (2 * N * N))) (cmVar N (q.2.2.1 * (2 * N * N))) (cmVar N (q.2.2.2 * (2 * N * N))))) = _
    rw [ev_plaq]
  rw [e0, e0]
  have e1 := rtr_congrB N _ _ (plaqQ_congrB N _ _ _ _ _ _ _ _ (lk_flip N l ρ q.1) (lk_flip N l ρ q.2.1) (lk_flip N l ρ q.2.2.1) (lk_flip N l ρ q.2.2.2))
  rw [e1]
  have e2 : ∀ A B C D : CQ, rtr N (plaqQ N (smC (σl l q.1) A) (smC (σl l q.2.1) B) (smC (σl l q.2.2.1) C) (smC (σl l q.2.2.2) D)) =
      ratR.mul (σp l q) (rtr N (plaqQ N A B C D)) := fun A B C D => by
    unfold rtr
    rw [← sQ_mul]
    exact sQ_ext N _ _ (fun i => congrArg Prod.fst (plaqQ_sm N _ _ _ _ A B C D i i))
  rw [e2]
  generalize rtr N _ = x
  generalize σp l q = y
  generalize qdiv oneQ (qN N) = z
  lib_ring

/-! ## the twisted partition functions -/

/-- the signed plaquette after the flip of link l -/
def fl (l : Nat) (e : Q × Nat × Nat × Nat × Nat) : Q × Nat × Nat × Nat × Nat := (ratR.mul (σp l e.2) e.1, e.2)

theorem ev_YL (N : Nat) (hN : 0 < N) (β : Q) (l : Nat) (ρ : Nat → Q) : ∀ L : List (Q × Nat × Nat × Nat × Nat),
    evP (fun v => ratR.mul (sv (2 * N * N) l v) (ρ v)) (TwistBox.YL N β L) = evP ρ (TwistBox.YL N β (L.map (fl l)))
  | [] => by
    show evP _ (mpC ratR.zero) = evP _ (mpC ratR.zero)
    rw [evP_C, evP_C]
  | e :: r => by
    show evP _ (mpAdd (mpMul (mpC (ratR.mul β e.1)) (wM N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) (TwistBox.YL N β r)) =
      evP ρ (mpAdd (mpMul (mpC (ratR.mul β (ratR.mul (σp l e.2) e.1))) (wM N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) (TwistBox.YL N β (r.map (fl l))))
    rw [LinkW.eA, LinkW.eM, LinkW.eA, LinkW.eM, evP_C, evP_C, ev_YL N hN β l ρ r, w_flip N hN l ρ e.2]
    generalize evP ρ (wM N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = x
    generalize evP ρ (TwistBox.YL N β (r.map (fl l))) = y
    generalize σp l e.2 = z
    lib_ring

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h) (n : Nat)

theorem ev_pwg (ρ : Nat → Q) (Y : MP) : ∀ m, evP ρ (JensenHaar.pwH ratR ratO (HaarGenE.haarGen G h hh n) Y m) = LinkIntegral.pwR ratR (evP ρ Y) m
  | 0 => evP_C ρ oneQ
  | m + 1 => by
    show evP ρ (mpMul (JensenHaar.pwH ratR ratO (HaarGenE.haarGen G h hh n) Y m) Y) = ratR.mul (LinkIntegral.pwR ratR (evP ρ Y) m) (evP ρ Y)
    exact (LinkW.eM ρ _ _).trans (congrArg (fun t => ratR.mul t (evP ρ Y)) (ev_pwg ρ Y m))

theorem ev_EHg (ρ : Nat → Q) (Y : MP) : ∀ m, evP ρ (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh n) Y m) = PolyJensen.E ratR (evP ρ Y) m
  | 0 => evP_C ρ oneQ
  | m + 1 => by
    show evP ρ (mpAdd (JensenHaar.pwH ratR ratO (HaarGenE.haarGen G h hh n) Y (m + 1)) (mpMul (mpC (SU2Char.cN ratR (m + 1))) (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh n) Y m))) =
      ratR.add (LinkIntegral.pwR ratR (evP ρ Y) (m + 1)) (ratR.mul (SU2Char.cN ratR (m + 1)) (PolyJensen.E ratR (evP ρ Y) m))
    have a2 : evP ρ (mpMul (mpC (SU2Char.cN ratR (m + 1))) (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh n) Y m)) =
        ratR.mul (SU2Char.cN ratR (m + 1)) (PolyJensen.E ratR (evP ρ Y) m) :=
      (LinkW.eM ρ _ _).trans ((congrArg (fun t => ratR.mul t _) (evP_C ρ _)).trans (congrArg (fun t => ratR.mul (SU2Char.cN ratR (m + 1)) t) (ev_EHg ρ Y m)))
    exact (LinkW.eA ρ _ _).trans ((congrArg (fun t => ratR.add t _) (ev_pwg G h hh n ρ Y (m + 1))).trans (congrArg (fun t => ratR.add _ t) a2))

/-- the truncated exponentials of Y and of Y with one flipped link have the same integral -/
theorem I_flip (hodd : ∀ m : List Nat, od m.length = true → h [(oneQ, m)] = ratR.zero) (l : Nat) (hl : l < n) (Y Y' : MP)
    (e : ∀ ρ, evP (fun v => ratR.mul (sv (2 * G.N * G.N) l v) (ρ v)) Y = evP ρ Y') (m : Nat) :
    (HaarGenE.haarGen G h hh n).I (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh n) Y' m) =
      (HaarGenE.haarGen G h hh n).I (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh n) Y m) := by
  show integN G h n (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh n) Y' m) = integN G h n (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh n) Y m)
  rw [← integN_flip G h hodd n l hl (JensenHaar.EH ratR ratO (HaarGenE.haarGen G h hh n) Y m)]
  exact integN_peq G h hh n _ _ (fun ρ =>
    (ev_EHg G h hh n ρ Y' m).trans ((congrArg (fun t => PolyJensen.E ratR t m) (e ρ).symm).trans
      ((ev_flipP ρ (2 * G.N * G.N) l _).trans (ev_EHg G h hh n (fun v => ratR.mul (sv (2 * G.N * G.N) l v) (ρ v)) Y m)).symm))

end

/-- n! times the truncated partition function of order n with the signed plaquettes L -/
def TL (L : List (Q × Nat × Nat × Nat × Nat)) (k : Nat) (β : Q) (n : Nat) : Q :=
  (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (TwistBox.nL k)).I
    (JensenHaar.EH ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (TwistBox.nL k)) (TwistBox.YL SU2.N β L) n)

theorem tz_tl (F : List (Nat × Nat)) (k : Nat) (β : Q) (n : Nat) :
    TwistBox.TZ SU2 haarSU2 HaarOKSU2.haar_ok F k β n = TL (TwistBox.plq F k) k β n := rfl

/-- **the signs at one link can be changed** -/
theorem tl_flip (L : List (Q × Nat × Nat × Nat × Nat)) (k : Nat) (β : Q) (n l : Nat) (hl : l < TwistBox.nL k) :
    TL (L.map (fl l)) k β n = TL L k β n :=
  I_flip SU2 haarSU2 HaarOKSU2.haar_ok (TwistBox.nL k) odd_su2 l hl _ _ (fun ρ => ev_YL SU2.N (Nat.succ_pos 1) β l ρ L) n

/-- **the signs at any list of links can be changed** -/
theorem tl_flips (L : List (Q × Nat × Nat × Nat × Nat)) (k : Nat) (β : Q) (n : Nat) : ∀ ls : List Nat, (∀ l, l ∈ ls → l < TwistBox.nL k) →
    TL (ls.foldr (fun l L => L.map (fl l)) L) k β n = TL L k β n
  | [], _ => rfl
  | l :: ls, h => (tl_flip _ k β n l (h l (List.Mem.head _))).trans (tl_flips L k β n ls (fun l' h' => h l' (List.Mem.tail _ h')))

end LinkSign

#print axioms LinkSign.odd_su2
#print axioms LinkSign.integN_flip
#print axioms LinkSign.w_flip
#print axioms LinkSign.I_flip
#print axioms LinkSign.tl_flip
#print axioms LinkSign.tl_flips
