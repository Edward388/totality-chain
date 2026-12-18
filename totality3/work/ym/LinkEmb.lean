/-
  ym/LinkEmb — T45C-g5 step g5-9c, first piece: renumbering links along an injection.  The Haar integral over n₂
  links of a polynomial that only uses the links φ(0), …, φ(n₁−1), φ injective, equals the integral over n₁ links of
  the polynomial before the renumbering.  In the chain this is needed because periodic boxes of different sizes have
  different link sets: the correlation of the plaquettes in a fixed ball is the same number in every box that contains
  the ball.  The renumbering is any map f of the variables with f(c B + r) = φ(c) B + r on the blocks c < n₁
  (B = 2N² variables per link).
    prodB_one     a product of ones
    prodB_pull    ∏_b g b = g k ∏_b g[k ↦ 1] b
    prodB_emb     ∏_{b<n₂} g b = ∏_{c<n₁} g (φ c) if g = 1 outside the image of φ
    bp_emb        block φ(c) of the renumbered monomial = block c of the monomial
    bp_out        a block outside the image of φ is empty
    integ_emb     **integN n₂ (renumbered F) = integN n₁ F**
  Lean 4 core only, no axioms.
-/
import ym.SwapBlk
import ym.GSIter

namespace LinkEmb

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP RevBlock RevPart

/-! ## products -/

theorem prodB_one (g : Nat → Q) : ∀ n : Nat, (∀ b, b < n → g b = oneQ) → prodB g 0 n = oneQ
  | 0, _ => rfl
  | n + 1, e => by
    rw [prodB_snoc, prodB_one g n (fun b hb => e b (Nat.lt_succ_of_lt hb)), Nat.zero_add, e n (Nat.lt_succ_self n)]
    show ratR.mul ratR.one ratR.one = ratR.one
    lib_ring

theorem upd_ne (g : Nat → Q) (k b : Nat) (hne : b ≠ k) : GSIter.upd g k oneQ b = g b := by
  unfold GSIter.upd
  rw [SMatLook.beq_f hne]
  rfl

/-- one factor pulled out -/
theorem prodB_pull (g : Nat → Q) (k : Nat) : ∀ n : Nat, k < n → prodB g 0 n = mulQ (g k) (prodB (GSIter.upd g k oneQ) 0 n)
  | 0, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, hk => by
    rw [prodB_snoc, prodB_snoc, Nat.zero_add]
    cases GSIter.lt_succ_cases k n hk with
    | inl e =>
      subst e
      have s : prodB (GSIter.upd g k oneQ) 0 k = prodB g 0 k :=
        prodB_congr_lt _ _ k (fun b hb => upd_ne g k b (fun e => Nat.lt_irrefl k (e ▸ hb)))
      rw [s, GSIter.upd_eq]
      show ratR.mul (prodB g 0 k) (g k) = ratR.mul (g k) (ratR.mul (prodB g 0 k) ratR.one)
      lib_ring
    | inr hl =>
      rw [prodB_pull g k n hl, upd_ne g k n (fun e => by
        rw [← e] at hl
        exact Nat.lt_irrefl n hl)]
      show ratR.mul (ratR.mul (g k) (prodB (GSIter.upd g k oneQ) 0 n)) (g n) =
        ratR.mul (g k) (ratR.mul (prodB (GSIter.upd g k oneQ) 0 n) (g n))
      lib_ring

/-- **reindexing a product along an injection** -/
theorem prodB_emb (φ : Nat → Nat) (n2 : Nat) : ∀ (n1 : Nat) (g : Nat → Q), (∀ c, c < n1 → φ c < n2) →
    (∀ c d, c < n1 → d < n1 → φ c = φ d → c = d) → (∀ b, b < n2 → (∀ c, c < n1 → φ c ≠ b) → g b = oneQ) →
    prodB g 0 n2 = prodB (fun c => g (φ c)) 0 n1
  | 0, g, _, _, h1 => prodB_one g n2 (fun b hb => h1 b hb (fun c hc => absurd hc (Nat.not_lt_zero c)))
  | n1 + 1, g, hr, hi, h1 => by
    have hk := hr n1 (Nat.lt_succ_self n1)
    have ih := prodB_emb φ n2 n1 (GSIter.upd g (φ n1) oneQ) (fun c hc => hr c (Nat.lt_succ_of_lt hc))
      (fun c d hc hd => hi c d (Nat.lt_succ_of_lt hc) (Nat.lt_succ_of_lt hd))
      (fun b hb ho => by
        cases e : Nat.beq b (φ n1) with
        | true =>
          rw [SMatLook.beq_t e]
          exact GSIter.upd_eq g (φ n1) oneQ
        | false =>
          have hne : b ≠ φ n1 := fun e' => by
            rw [e', beq_rfl] at e
            exact Bool.noConfusion e
          rw [upd_ne g (φ n1) b hne]
          refine h1 b hb (fun c hc => ?_)
          cases GSIter.lt_succ_cases c n1 hc with
          | inl ec => rw [ec]; exact fun e' => hne e'.symm
          | inr hl => exact ho c hl)
    have c1 : prodB (fun c => GSIter.upd g (φ n1) oneQ (φ c)) 0 n1 = prodB (fun c => g (φ c)) 0 n1 :=
      prodB_congr_lt _ _ n1 (fun c hc => upd_ne g (φ n1) (φ c) (fun e => by
        have e2 := hi c n1 (Nat.lt_succ_of_lt hc) (Nat.lt_succ_self n1) e
        rw [e2] at hc
        exact Nat.lt_irrefl n1 hc))
    rw [prodB_pull g (φ n1) n2 hk, ih, c1, prodB_snoc, Nat.zero_add]
    show ratR.mul (g (φ n1)) (prodB (fun c => g (φ c)) 0 n1) = ratR.mul (prodB (fun c => g (φ c)) 0 n1) (g (φ n1))
    lib_ring

/-! ## blocks -/

/-- every variable of m lies in a block below n -/
def InBlk (B n : Nat) (m : List Nat) : Prop := ∀ v, v ∈ m → ∃ c r, c < n ∧ r < B ∧ v = c * B + r

/-- f moves the block c to the block φ c, for c < n -/
def Moves (B n : Nat) (φ f : Nat → Nat) : Prop := ∀ c r, c < n → r < B → f (c * B + r) = φ c * B + r

theorem fm_congr_mem (P P' : Nat → Bool) (g g' f : Nat → Nat) : ∀ m : List Nat, (∀ v, v ∈ m → P (f v) = P' v) →
    (∀ v, v ∈ m → P' v = true → g (f v) = g' v) → ((m.map f).filter P).map g = (m.filter P').map g'
  | [], _, _ => rfl
  | a :: m, hP, hg => by
    have ih := fm_congr_mem P P' g g' f m (fun v hv => hP v (List.Mem.tail _ hv)) (fun v hv => hg v (List.Mem.tail _ hv))
    have pa := hP a (List.Mem.head _)
    cases e : P' a with
    | true =>
      show (List.filter P (f a :: m.map f)).map g = _
      rw [filter_cons_t (p := P) _ (pa.trans e), filter_cons_t (p := P') _ e]
      show g (f a) :: _ = g' a :: _
      rw [hg a (List.Mem.head _) e, ih]
    | false =>
      show (List.filter P (f a :: m.map f)).map g = _
      rw [filter_cons_f (p := P) _ (pa.trans e), filter_cons_f (p := P') _ e]
      exact ih

theorem beq_emb (φ : Nat → Nat) (n1 c d : Nat) (hi : ∀ c d, c < n1 → d < n1 → φ c = φ d → c = d) (hc : c < n1)
    (hd : d < n1) : Nat.beq (φ c) (φ d) = Nat.beq c d := by
  cases e : Nat.beq c d with
  | true => rw [SMatLook.beq_t e]; exact beq_rfl _
  | false =>
    refine SMatLook.beq_f (fun e' => ?_)
    rw [hi c d hc hd e', beq_rfl] at e
    exact Bool.noConfusion e

/-- **block φ(c) of the renumbered monomial is block c of the monomial** -/
theorem bp_emb (B n1 : Nat) (φ f : Nat → Nat) (hf : Moves B n1 φ f)
    (hi : ∀ c d, c < n1 → d < n1 → φ c = φ d → c = d) (c : Nat) (hc : c < n1) (m : List Nat) (hm : InBlk B n1 m) :
    blockPart B (φ c) (m.map f) = blockPart B c m :=
  fm_congr_mem (inB B (φ c)) (inB B c) (fun v => v - φ c * B) (fun v => v - c * B) f m
    (fun v hv => by
      obtain ⟨d, r, hd, hr, e⟩ := hm v hv
      rw [e, hf d r hd hr, inB_dec _ _ _ _ hr, inB_dec _ _ _ _ hr]
      exact beq_emb φ n1 c d hi hc hd)
    (fun v hv ht => by
      obtain ⟨d, r, hd, hr, e⟩ := hm v hv
      rw [e, inB_dec _ _ _ _ hr] at ht
      have ecd : c = d := SMatLook.beq_t ht
      show f v - φ c * B = v - c * B
      rw [e, hf d r hd hr, ecd, LibNatSub.add_sub_l, LibNatSub.add_sub_l])

theorem filter_none (P : Nat → Bool) : ∀ m : List Nat, (∀ v, v ∈ m → P v = false) → m.filter P = []
  | [], _ => rfl
  | a :: m, h => by
    rw [filter_cons_f (p := P) _ (h a (List.Mem.head _))]
    exact filter_none P m (fun v hv => h v (List.Mem.tail _ hv))

theorem mem_map_ex (f : Nat → Nat) : ∀ (m : List Nat) (v : Nat), v ∈ m.map f → ∃ u, u ∈ m ∧ v = f u
  | a :: m, v, h => by
    change v ∈ f a :: m.map f at h
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨u, hu, e⟩ := mem_map_ex f m v h'
      exact ⟨u, List.Mem.tail _ hu, e⟩

/-- **a block outside the image is empty** -/
theorem bp_out (B n1 : Nat) (φ f : Nat → Nat) (hf : Moves B n1 φ f) (b : Nat) (hb : ∀ c, c < n1 → φ c ≠ b)
    (m : List Nat) (hm : InBlk B n1 m) : blockPart B b (m.map f) = [] := by
  show ((m.map f).filter (inB B b)).map (fun v => v - b * B) = []
  rw [filter_none (inB B b) (m.map f) (fun v hv => by
    obtain ⟨u, hu, e⟩ := mem_map_ex f m v hv
    obtain ⟨d, r, hd, hr, e'⟩ := hm u hu
    rw [e, e', hf d r hd hr, inB_dec _ _ _ _ hr]
    exact SMatLook.beq_f (fun e2 => hb d hd e2.symm))]
  rfl

/-! ## the integral -/

def embP (f : Nat → Nat) (F : MP) : MP := F.map (fun t => (t.1, t.2.map f))

theorem ev_embP (ρ : Nat → Q) (f : Nat → Nat) : ∀ F : MP, evP ρ (embP f F) = evP (fun v => ρ (f v)) F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (evMono ρ (m.map f))) (evP ρ (embP f r)) = addQ (mulQ c (evMono (fun v => ρ (f v)) m)) _
    rw [HaarSwap.evMono_map, ev_embP ρ f r]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem integMono_emb (n1 n2 : Nat) (φ f : Nat → Nat) (hf : Moves (2 * G.N * G.N) n1 φ f)
    (hr : ∀ c, c < n1 → φ c < n2) (hi : ∀ c d, c < n1 → d < n1 → φ c = φ d → c = d) (m : List Nat)
    (hm : InBlk (2 * G.N * G.N) n1 m) : integMonoN G h n2 (m.map f) = integMonoN G h n1 m := by
  unfold integMonoN
  rw [foldr_prodB, foldr_prodB, prodB_emb φ n2 n1 _ hr hi (fun b _ ho => by
    show h [(oneQ, blockPart (2 * G.N * G.N) b (m.map f))] = oneQ
    rw [bp_out _ n1 φ f hf b ho m hm]
    exact hh.norm)]
  exact prodB_congr_lt _ _ n1 (fun c hc => by
    show h [(oneQ, blockPart (2 * G.N * G.N) (φ c) (m.map f))] = _
    rw [bp_emb _ n1 φ f hf hi c hc m hm])

include hh in
/-- **the Haar integral does not see an injective renumbering of the links** -/
theorem integ_emb (n1 n2 : Nat) (φ f : Nat → Nat) (hf : Moves (2 * G.N * G.N) n1 φ f)
    (hr : ∀ c, c < n1 → φ c < n2) (hi : ∀ c d, c < n1 → d < n1 → φ c = φ d → c = d) :
    ∀ F : MP, (∀ t, t ∈ F → InBlk (2 * G.N * G.N) n1 t.2) → integN G h n2 (embP f F) = integN G h n1 F
  | [], _ => rfl
  | (c, m) :: r, hF => by
    show addQ (mulQ c (integMonoN G h n2 (m.map f))) (integN G h n2 (embP f r)) =
      addQ (mulQ c (integMonoN G h n1 m)) (integN G h n1 r)
    rw [integMono_emb G h hh n1 n2 φ f hf hr hi m (hF (c, m) (List.Mem.head _)),
      integ_emb n1 n2 φ f hf hr hi r (fun t ht => hF t (List.Mem.tail _ ht))]

end

end LinkEmb

#print axioms LinkEmb.prodB_pull
#print axioms LinkEmb.prodB_emb
#print axioms LinkEmb.bp_emb
#print axioms LinkEmb.bp_out
#print axioms LinkEmb.ev_embP
#print axioms LinkEmb.integ_emb
