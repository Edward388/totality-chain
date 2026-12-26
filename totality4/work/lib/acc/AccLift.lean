/-
  lib/acc/AccLift.lean — T46 shared library, P vs NP cell 5' (round 606, Yu ladder Y6d). Moving linear forms from a
  constructive field F of characteristic 3 to its quadratic extension F(sqrt beta) (AccQExt), u -> up u = (u, 0):
  independence is kept (indep_up); the minimum-support condition is kept for monotone bounds (ms_up: a subspace of
  the extension spanned by lifted forms splits into two components over F, a greedy independent subfamily of the
  components spans them (extract), and the Steinitz bound over the extension compares dimensions); the square-zero
  algebra maps along c -> (c, 0) as a ring map sending lin u to lin (up u) and PS U to PS (up U) (mapSq_PS), so a
  nonzero product of squares over the extension forces a nonzero one over F (ps_down).
    up, c1, c2, comps, mem_map_of, lcF_up, len_map', indep_up, inSp_comp, recon, up_span, extract, comps_mem,
    comps_in, anyNZ_ex, suppL_mono2, ms_up, mapSq, mapSq_zero, mapSq_one, mapSq_add, mapSq_mul, mapSq_cst,
    mapSq_lin, mapSq_PS, ps_down
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccThm7B
namespace LibAccLift
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR cst)
open LibAccALMTop (lin)
open LibAccThm5Lin (Fld)
open LibAccVecSp (lcF InSp inSp_trans inSp_mono)
open LibAccEch2 (Indep)
open LibAccQG (PS)
open LibAccMS (anyNZ suppL MS anyNZ_true)
open LibAccElim (memD indep_cons steinitz)
open LibAccQExt (pair_eq qR qF qF_one emb emb_add emb_mul mem_map_inv)

variable {R : Type} {K : CRing R}

def up (K : CRing R) (u : Nat → R) : Nat → R × R := fun j => (u j, K.zero)
def c1 (w : Nat → R × R) : Nat → R := fun j => (w j).1
def c2 (w : Nat → R × R) : Nat → R := fun j => (w j).2

def comps : List (Nat → R × R) → List (Nat → R)
  | [] => []
  | w :: W => c1 w :: c2 w :: comps W

theorem mem_map_of {X Y : Type} (f : X → Y) : ∀ (L : List X) x, x ∈ L → f x ∈ L.map f
  | [], _, h => nomatch h
  | a :: L, x, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail (f a) (mem_map_of f L x h2)

theorem lcF_up (β : R) : ∀ (L : List (Nat → R)) (c : Nat → R × R) j,
    lcF (qR K β) (L.map (up K)) c j = (lcF K L (fun i => (c i).1) j, lcF K L (fun i => (c i).2) j)
  | [], _, _ => rfl
  | u :: L, c, j => by
    show (qR K β).add ((qR K β).mul (c 0) (up K u j)) (lcF (qR K β) (L.map (up K)) (fun i => c (i + 1)) j) = _
    rw [lcF_up β L (fun i => c (i + 1)) j]
    show (K.add (K.add (K.mul (c 0).1 (u j)) (K.mul β (K.mul (c 0).2 K.zero))) (lcF K L (fun i => (c (i + 1)).1) j),
      K.add (K.add (K.mul (c 0).1 K.zero) (K.mul (c 0).2 (u j))) (lcF K L (fun i => (c (i + 1)).2) j))
      = (K.add (K.mul (c 0).1 (u j)) (lcF K L (fun i => (c (i + 1)).1) j), K.add (K.mul (c 0).2 (u j)) (lcF K L (fun i => (c (i + 1)).2) j))
    exact pair_eq (by lib_ring) (by lib_ring)

theorem len_map' {X Y : Type} (f : X → Y) : ∀ L : List X, (L.map f).length = L.length
  | [] => rfl
  | _ :: L => congrArg (· + 1) (len_map' f L)

/-- **Independence goes up.** -/
theorem indep_up (β : R) (N : Nat) (L : List (Nat → R)) (hi : Indep K N L) : Indep (qR K β) N (L.map (up K)) := by
  intro c hc i hil
  have h1' : ∀ j, j < N → lcF K L (fun i => (c i).1) j = K.zero := fun j hj => congrArg Prod.fst ((lcF_up β L c j).symm.trans (hc j hj))
  have h2' : ∀ j, j < N → lcF K L (fun i => (c i).2) j = K.zero := fun j hj => congrArg Prod.snd ((lcF_up β L c j).symm.trans (hc j hj))
  have hil' : i < L.length := by rw [← len_map' (up K) L]; exact hil
  exact Eq.trans (show c i = ((c i).1, (c i).2) from rfl) (pair_eq (hi _ h1' i hil') (hi _ h2' i hil'))

/-- The two components of a combination of lifted forms are combinations over F. -/
theorem inSp_comp (β : R) (N : Nat) (L : List (Nat → R)) (w : Nat → R × R) (h : InSp (qR K β) N (L.map (up K)) w) :
    InSp K N L (c1 w) ∧ InSp K N L (c2 w) := by
  induction h with
  | zero => exact ⟨InSp.zero, InSp.zero⟩
  | gen v hv =>
    obtain ⟨u, hu, e⟩ := mem_map_inv _ L v hv
    subst e
    exact ⟨InSp.gen u hu, InSp.zero⟩
  | add v w _ _ i1 i2 => exact ⟨InSp.add _ _ i1.1 i2.1, InSp.add _ _ i1.2 i2.2⟩
  | smul c v _ i1 =>
    refine ⟨InSp.congr _ _ (InSp.add _ _ (InSp.smul c.1 _ i1.1) (InSp.smul (K.mul β c.2) _ i1.2)) (fun j _ => ?_),
      InSp.add _ _ (InSp.smul c.1 _ i1.2) (InSp.smul c.2 _ i1.1)⟩
    show K.add (K.mul c.1 (v j).1) (K.mul (K.mul β c.2) (v j).2) = K.add (K.mul c.1 (v j).1) (K.mul β (K.mul c.2 (v j).2))
    lib_ring
  | congr v w _ he i1 =>
    exact ⟨InSp.congr _ _ i1.1 (fun j hj => congrArg Prod.fst (he j hj)), InSp.congr _ _ i1.2 (fun j hj => congrArg Prod.snd (he j hj))⟩

/-- w = up(c1 w) + s up(c2 w). -/
theorem recon (β : R) (N : Nat) (w : Nat → R × R) : InSp (qR K β) N [up K (c1 w), up K (c2 w)] w :=
  InSp.congr _ _ (InSp.add _ _ (InSp.gen _ (List.Mem.head _))
    (InSp.smul (K.zero, K.one) _ (InSp.gen _ (List.Mem.tail _ (List.Mem.head _))))) (fun j _ => by
      show (K.add (w j).1 (K.add (K.mul K.zero (w j).2) (K.mul β (K.mul K.one K.zero))),
        K.add K.zero (K.add (K.mul K.zero K.zero) (K.mul K.one (w j).2))) = ((w j).1, (w j).2)
      exact pair_eq (by lib_ring) (by lib_ring))

/-- Lifting keeps spans. -/
theorem up_span (β : R) (N : Nat) (B : List (Nat → R)) (g : Nat → R) (h : InSp K N B g) :
    InSp (qR K β) N (B.map (up K)) (up K g) := by
  induction h with
  | zero => exact InSp.zero
  | gen v hv => exact InSp.gen _ (mem_map_of (up K) B v hv)
  | add v w _ _ i1 i2 =>
    exact InSp.congr _ _ (InSp.add _ _ i1 i2) (fun j _ => pair_eq rfl (by show K.add K.zero K.zero = K.zero; lib_ring))
  | smul c v _ i1 =>
    exact InSp.congr _ _ (InSp.smul (emb K c) _ i1) (fun j _ => by
      show (K.add (K.mul c (v j)) (K.mul β (K.mul K.zero K.zero)), K.add (K.mul c K.zero) (K.mul K.zero (v j))) = (K.mul c (v j), K.zero)
      exact pair_eq (by lib_ring) (by lib_ring))
  | congr v w _ he i1 => exact InSp.congr _ _ i1 (fun j hj => pair_eq (he j hj) rfl)

/-- **A greedy independent subfamily spanning a list.** -/
theorem extract (F : Fld K) (N : Nat) : ∀ L : List (Nat → R),
    ∃ B : List (Nat → R), Indep K N B ∧ (∀ b, b ∈ B → b ∈ L) ∧ ∀ g, g ∈ L → InSp K N B g
  | [] => ⟨[], (fun _ _ i hi => absurd hi (Nat.not_lt_zero i)), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | g :: L => by
    obtain ⟨B, hiB, hsub, hspan⟩ := extract F N L
    cases memD F N B g with
    | inl hg =>
      refine ⟨B, hiB, fun b hb => List.Mem.tail g (hsub b hb), fun g' hg' => ?_⟩
      cases hg' with
      | head => exact hg
      | tail _ h => exact hspan g' h
    | inr hg =>
      refine ⟨g :: B, indep_cons F N g B hiB hg, fun b hb => ?_, fun g' hg' => ?_⟩
      · cases hb with
        | head => exact List.Mem.head L
        | tail _ h => exact List.Mem.tail g (hsub b h)
      · cases hg' with
        | head => exact InSp.gen g (List.Mem.head B)
        | tail _ h => exact inSp_mono K N B (g :: B) (fun w hw => List.Mem.tail g hw) g' (hspan g' h)

theorem comps_mem : ∀ (W : List (Nat → R × R)) b, b ∈ comps W → ∃ w, w ∈ W ∧ (b = c1 w ∨ b = c2 w)
  | [], _, h => nomatch h
  | w :: W, b, h => by
    cases h with
    | head => exact ⟨w, List.Mem.head W, Or.inl rfl⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨w, List.Mem.head W, Or.inr rfl⟩
      | tail _ h3 => obtain ⟨w', hw', e⟩ := comps_mem W b h3; exact ⟨w', List.Mem.tail w hw', e⟩

theorem comps_in : ∀ (W : List (Nat → R × R)) w, w ∈ W → c1 w ∈ comps W ∧ c2 w ∈ comps W
  | [], _, h => nomatch h
  | v :: W, w, h => by
    cases h with
    | head => exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
    | tail _ h2 =>
      obtain ⟨a, b⟩ := comps_in W w h2
      exact ⟨List.Mem.tail _ (List.Mem.tail _ a), List.Mem.tail _ (List.Mem.tail _ b)⟩

theorem anyNZ_ex {S : Type} (dz : S → Bool) : ∀ (L : List (Nat → S)) j, anyNZ dz L j = true → ∃ w, w ∈ L ∧ dz (w j) = false
  | [], _, h => nomatch h
  | w :: L, j, h => by
    cases e : dz (w j) with
    | false => exact ⟨w, List.Mem.head L, e⟩
    | true =>
      have h' : (!dz (w j) || anyNZ dz L j) = true := h
      rw [e] at h'
      obtain ⟨v, hv, ev⟩ := anyNZ_ex dz L j h'
      exact ⟨v, List.Mem.tail w hv, ev⟩

theorem suppL_mono2 {S T : Type} (dz1 : S → Bool) (dz2 : T → Bool) (G : List (Nat → S)) (W : List (Nat → T))
    (h : ∀ j, anyNZ dz1 G j = true → anyNZ dz2 W j = true) : ∀ N, suppL dz1 G N ≤ suppL dz2 W N
  | 0 => Nat.le_refl 0
  | N + 1 => by
    show suppL dz1 G N + cond (anyNZ dz1 G N) 1 0 ≤ suppL dz2 W N + cond (anyNZ dz2 W N) 1 0
    have ih := suppL_mono2 dz1 dz2 G W h N
    cases e1 : anyNZ dz1 G N with
    | false => exact Nat.le_trans ih (Nat.le_add_right _ _)
    | true => rw [h N e1]; exact Nat.succ_le_succ ih

/-- **The minimum-support condition goes up.** -/
theorem ms_up (F : Fld K) (h1 : F.dz K.one = false) (β : R) (hβ : ∀ c, K.mul c c ≠ β) (N : Nat) (a : Nat → Nat)
    (ha : ∀ i j, i ≤ j → a i ≤ a j) (U : List (Nat → R)) (hm : MS F N a U) : MS (qF F β hβ) N a (U.map (up K)) := by
  intro W hiW hW hl
  have hG : ∀ g, g ∈ comps W → InSp K N U g := by
    intro g hg
    obtain ⟨w, hw, e⟩ := comps_mem W g hg
    have q := inSp_comp β N U w (hW w hw)
    cases e with
    | inl e => rw [e]; exact q.1
    | inr e => rw [e]; exact q.2
  obtain ⟨B, hiB, hsub, hspan⟩ := extract F N (comps W)
  have hWB : ∀ w, w ∈ W → InSp (qR K β) N (B.map (up K)) w := by
    intro w hw
    refine inSp_trans (qR K β) N (B.map (up K)) [up K (c1 w), up K (c2 w)] (fun x hx => ?_) w (recon β N w)
    cases hx with
    | head => exact up_span β N B _ (hspan _ (comps_in W w hw).1)
    | tail _ h2 =>
      cases h2 with
      | head => exact up_span β N B _ (hspan _ (comps_in W w hw).2)
      | tail _ h3 => exact nomatch h3
  have hlen : W.length ≤ B.length := by
    have q := steinitz (qF F β hβ) (qF_one F h1 β hβ) N (B.map (up K)) W hiW hWB
    rw [len_map'] at q; exact q
  have hmB := hm B hiB (fun b hb => hG b (hsub b hb)) (Nat.le_trans hl hlen)
  have hsupp : suppL F.dz B N ≤ suppL (qF F β hβ).dz W N := suppL_mono2 _ _ B W (fun j hj => by
    obtain ⟨b, hb, hz⟩ := anyNZ_ex F.dz B j hj
    obtain ⟨w, hw, e⟩ := comps_mem W b (hsub b hb)
    refine anyNZ_true (qF F β hβ) W j w hw ?_
    show (F.dz (w j).1 && F.dz (w j).2) = false
    cases e with
    | inl e => rw [e] at hz; have hz' : F.dz (w j).1 = false := hz; rw [hz']; rfl
    | inr e => rw [e] at hz; have hz' : F.dz (w j).2 = false := hz; rw [hz']; cases F.dz (w j).1 <;> rfl) N
  exact Nat.le_trans (ha _ _ hlen) (Nat.le_trans hmB hsupp)

/-- Coefficientwise map of the square-zero algebra. -/
def mapSq {S : Type} (f : R → S) : (n : Nat) → Sq R n → Sq S n
  | 0, x => f x
  | n + 1, p => (mapSq f n p.1, mapSq f n p.2)

theorem mapSq_zero (β : R) : ∀ n, mapSq (emb K) n (sqR K n).zero = (sqR (qR K β) n).zero
  | 0 => rfl
  | n + 1 => pair_eq (mapSq_zero β n) (mapSq_zero β n)

theorem mapSq_one (β : R) : ∀ n, mapSq (emb K) n (sqR K n).one = (sqR (qR K β) n).one
  | 0 => rfl
  | n + 1 => pair_eq (mapSq_one β n) (mapSq_zero β n)

theorem mapSq_add (β : R) : ∀ n (f g : Sq R n),
    mapSq (emb K) n ((sqR K n).add f g) = (sqR (qR K β) n).add (mapSq (emb K) n f) (mapSq (emb K) n g)
  | 0, f, g => emb_add β f g
  | n + 1, f, g => pair_eq (mapSq_add β n f.1 g.1) (mapSq_add β n f.2 g.2)

theorem mapSq_mul (β : R) : ∀ n (f g : Sq R n),
    mapSq (emb K) n ((sqR K n).mul f g) = (sqR (qR K β) n).mul (mapSq (emb K) n f) (mapSq (emb K) n g)
  | 0, f, g => emb_mul β f g
  | n + 1, f, g => by
    show (mapSq (emb K) n ((sqR K n).mul f.1 g.1), mapSq (emb K) n ((sqR K n).add ((sqR K n).mul f.1 g.2) ((sqR K n).mul f.2 g.1)))
      = ((sqR (qR K β) n).mul (mapSq (emb K) n f.1) (mapSq (emb K) n g.1),
         (sqR (qR K β) n).add ((sqR (qR K β) n).mul (mapSq (emb K) n f.1) (mapSq (emb K) n g.2))
           ((sqR (qR K β) n).mul (mapSq (emb K) n f.2) (mapSq (emb K) n g.1)))
    rw [mapSq_mul β n, mapSq_add β n, mapSq_mul β n, mapSq_mul β n]

theorem mapSq_cst (β c : R) : ∀ n, mapSq (emb K) n (cst K c n) = cst (qR K β) (emb K c) n
  | 0 => rfl
  | n + 1 => pair_eq (mapSq_cst β c n) (mapSq_zero β n)

theorem mapSq_lin (β : R) (u : Nat → R) : ∀ n, mapSq (emb K) n (lin K u n) = lin (qR K β) (up K u) n
  | 0 => rfl
  | n + 1 => pair_eq (mapSq_lin β u n) (mapSq_cst β (u n) n)

theorem mapSq_PS (β : R) (N : Nat) : ∀ U : List (Nat → R), mapSq (emb K) N (PS K N U) = PS (qR K β) N (U.map (up K))
  | [] => mapSq_one β N
  | u :: U => by
    show mapSq (emb K) N ((sqR K N).mul ((sqR K N).mul (lin K u N) (lin K u N)) (PS K N U))
      = (sqR (qR K β) N).mul ((sqR (qR K β) N).mul (lin (qR K β) (up K u) N) (lin (qR K β) (up K u) N)) (PS (qR K β) N (U.map (up K)))
    rw [mapSq_mul β N, mapSq_mul β N, mapSq_lin β u N, mapSq_PS β N U]

/-- **A nonzero product of squares upstairs is nonzero downstairs.** -/
theorem ps_down (β : R) (N : Nat) (U : List (Nat → R)) (h : PS (qR K β) N (U.map (up K)) ≠ (sqR (qR K β) N).zero) :
    PS K N U ≠ (sqR K N).zero := fun hz => h (by rw [← mapSq_PS β N U, hz, mapSq_zero β N])

end LibAccLift

#print axioms LibAccLift.up
#print axioms LibAccLift.c1
#print axioms LibAccLift.c2
#print axioms LibAccLift.comps
#print axioms LibAccLift.mem_map_of
#print axioms LibAccLift.lcF_up
#print axioms LibAccLift.len_map'
#print axioms LibAccLift.indep_up
#print axioms LibAccLift.inSp_comp
#print axioms LibAccLift.recon
#print axioms LibAccLift.up_span
#print axioms LibAccLift.extract
#print axioms LibAccLift.comps_mem
#print axioms LibAccLift.comps_in
#print axioms LibAccLift.anyNZ_ex
#print axioms LibAccLift.suppL_mono2
#print axioms LibAccLift.ms_up
#print axioms LibAccLift.mapSq
#print axioms LibAccLift.mapSq_zero
#print axioms LibAccLift.mapSq_one
#print axioms LibAccLift.mapSq_add
#print axioms LibAccLift.mapSq_mul
#print axioms LibAccLift.mapSq_cst
#print axioms LibAccLift.mapSq_lin
#print axioms LibAccLift.mapSq_PS
#print axioms LibAccLift.ps_down
