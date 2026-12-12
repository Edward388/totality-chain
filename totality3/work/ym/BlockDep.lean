/-
  ym/BlockDep — T45C-g1 step 31 (plaquette weights, part 6): a polynomial whose variables all lie in the blocks of the
  links of a mask S has a value at a configuration that depends only on the links in S (Indep.depOn).  The block of
  link b is the variables b·B, …, b·B + B − 1, B = 2N².
    VarsIn, vi_*        variables in the blocks of S, closed under +, ·, −, Σ, constants
    valOf_block         the value of variable b·B + r (r < B) is read from link b alone
    dep_blocks          VarsIn S F ⇒ depOn S (value of F)
    vi_link, vi_wM      the plaquette variable w_p of links a, b, c, d lies in their blocks
  Lean 4 core only, no axioms.
-/
import ym.PlaqW
import ym.Indep

namespace BlockDep

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg PlaqCert

/-- every variable of F lies in the block of a link of S -/
def VarsIn (B : Nat) (S : List Bool) (F : MP) : Prop :=
  ∀ t, t ∈ F → ∀ v, v ∈ t.2 → ∃ b r, v = b * B + r ∧ r < B ∧ Seeds.nthB S b = true

theorem vi_nil (B : Nat) (S : List Bool) : VarsIn B S [] := fun _ ht => nomatch ht

theorem vi_C (B : Nat) (S : List Bool) (c : Q) : VarsIn B S (mpC c) := fun t ht v hv => by
  cases ht with
  | head => exact nomatch hv
  | tail _ h => exact nomatch h

theorem vi_app {B : Nat} {S : List Bool} {p q : MP} (hp : VarsIn B S p) (hq : VarsIn B S q) : VarsIn B S (p ++ q) :=
  fun t ht => by
    rcases MPIdent.mem_app_or ht with h | h
    · exact hp t h
    · exact hq t h

theorem vi_scale {B : Nat} {S : List Bool} (c : Q) (m : List Nat) (hm : ∀ v, v ∈ m → ∃ b r, v = b * B + r ∧ r < B ∧ Seeds.nthB S b = true) :
    ∀ p : MP, VarsIn B S p → VarsIn B S (mpScale c m p)
  | [] => fun _ _ ht => nomatch ht
  | (d, n) :: r => fun hp t ht v hv => by
    cases ht with
    | head =>
      rcases MPIdent.mem_app_or hv with h | h
      · exact hm v h
      · exact hp (d, n) (List.Mem.head _) v h
    | tail _ h' => exact vi_scale c m hm r (fun t' ht' => hp t' (List.Mem.tail _ ht')) t h' v hv

theorem vi_mul {B : Nat} {S : List Bool} : ∀ p q : MP, VarsIn B S p → VarsIn B S q → VarsIn B S (mpMul p q)
  | [], _ => fun _ _ _ ht => nomatch ht
  | (c, m) :: r, q => fun hp hq =>
    vi_app (vi_scale c m (fun v hv => hp (c, m) (List.Mem.head _) v hv) q hq)
      (vi_mul r q (fun t ht => hp t (List.Mem.tail _ ht)) hq)

theorem vi_neg {B : Nat} {S : List Bool} {p : MP} (hp : VarsIn B S p) : VarsIn B S (mpNeg p) :=
  vi_scale _ [] (fun _ hv => nomatch hv) p hp

theorem vi_sub {B : Nat} {S : List Bool} {p q : MP} (hp : VarsIn B S p) (hq : VarsIn B S q) : VarsIn B S (mpSub p q) :=
  vi_app hp (vi_neg hq)

theorem vi_sumR {B : Nat} {S : List Bool} (f : Nat → MP) : ∀ n : Nat, (∀ m, m < n → VarsIn B S (f m)) →
    VarsIn B S (sumR f n)
  | 0, _ => vi_nil B S
  | n + 1, h => vi_app (vi_sumR f n (fun m hm => h m (Nat.lt_succ_of_lt hm))) (h n (Nat.lt_succ_self n))

/-! ## the value of a variable is read from its link -/

/-- the value of variable r of an optional link (absent links have value 1) -/
def optV : Option (Nat → Q) → Nat → Q
  | none, _ => oneQ
  | some σ, r => σ r

theorem valOf_block (B : Nat) : ∀ (c : List (Nat → Q)) (b r : Nat), r < B →
    HaarGenI.valOf B c (b * B + r) = optV (Indep.getO c b) r
  | [], _, _, _ => rfl
  | σ :: c, 0, r, hr => by
    rw [Nat.zero_mul, Nat.zero_add]
    show cond (Nat.blt r B) (σ r) _ = σ r
    have hx : Nat.blt r B = true := HaarGenP.ble_of_le hr
    rw [hx]
    rfl
  | σ :: c, b + 1, r, hr => by
    rw [HaarGenP.succ_mul' b B, show b * B + B + r = (b * B + r) + B from by
      rw [Nat.add_assoc, Nat.add_comm B r, ← Nat.add_assoc]]
    show cond (Nat.blt (b * B + r + B) B) _ (HaarGenI.valOf B c (b * B + r + B - B)) = optV (Indep.getO c b) r
    rw [HaarGenJ.blt_big]
    show HaarGenI.valOf B c (b * B + r + B - B) = _
    rw [LibNatSub.add_sub_r]
    exact valOf_block B c b r hr

theorem evMono_on {f g : Nat → Q} : ∀ m : List Nat, (∀ v, v ∈ m → f v = g v) → evMono f m = evMono g m
  | [], _ => rfl
  | v :: m, e => by
    show mulQ (f v) (evMono f m) = mulQ (g v) (evMono g m)
    rw [e v (List.Mem.head _), evMono_on m (fun w hw => e w (List.Mem.tail _ hw))]

theorem evP_on {f g : Nat → Q} : ∀ F : MP, (∀ t, t ∈ F → ∀ v, v ∈ t.2 → f v = g v) → evP f F = evP g F
  | [], _ => rfl
  | (c, m) :: r, e => by
    show addQ (mulQ c (evMono f m)) (evP f r) = addQ (mulQ c (evMono g m)) (evP g r)
    rw [evMono_on m (fun v hv => e (c, m) (List.Mem.head _) v hv), evP_on r (fun t ht => e t (List.Mem.tail _ ht))]

/-- **a polynomial in the blocks of S depends only on the links of S** -/
theorem dep_blocks (N : Nat) (S : List Bool) (F : MP) (hF : VarsIn (2 * N * N) S F) :
    Indep.depOn S (fun c => HaarGenI.evC N F c) := fun c c' hag =>
  evP_on F (fun t ht v hv => by
    obtain ⟨b, r, hv', hr, hb⟩ := hF t ht v hv
    rw [hv', valOf_block _ c b r hr, valOf_block _ c' b r hr, hag b hb])

/-! ## the plaquette variable -/

theorem vi_link (N b : Nat) (S : List Bool) (hb : Seeds.nthB S b = true) (i j : Nat) (hi : i < N) (hj : j < N) :
    VarsIn (2 * N * N) S (linkV N b i j).1 ∧ VarsIn (2 * N * N) S (linkV N b i j).2 := by
  have h1 : 2 * (i * N + j) + 1 < 2 * N * N := PlaqUnit.idx_lt N i j hi hj
  constructor
  · intro t ht v hv
    cases ht with
    | head =>
      cases hv with
      | head => exact ⟨b, 2 * (i * N + j), rfl, Nat.lt_of_succ_lt h1, hb⟩
      | tail _ h => exact nomatch h
    | tail _ h => exact nomatch h
  · intro t ht v hv
    cases ht with
    | head =>
      cases hv with
      | head => exact ⟨b, 2 * (i * N + j) + 1, Nat.add_assoc _ _ _, h1, hb⟩
      | tail _ h => exact nomatch h
    | tail _ h => exact nomatch h

/-- matrices whose entries (i, j < N) lie in the blocks of S -/
def MIn (N : Nat) (S : List Bool) (A : CM) : Prop :=
  ∀ i j, i < N → j < N → VarsIn (2 * N * N) S (A i j).1 ∧ VarsIn (2 * N * N) S (A i j).2

theorem mi_mul (N : Nat) (S : List Bool) (A C : CM) (hA : MIn N S A) (hC : MIn N S C) : MIn N S (cmMul N A C) :=
  fun i j hi hj => ⟨vi_sumR _ N (fun k hk => vi_sub (vi_mul _ _ (hA i k hi hk).1 (hC k j hk hj).1)
      (vi_mul _ _ (hA i k hi hk).2 (hC k j hk hj).2)),
    vi_sumR _ N (fun k hk => vi_app (vi_mul _ _ (hA i k hi hk).1 (hC k j hk hj).2)
      (vi_mul _ _ (hA i k hi hk).2 (hC k j hk hj).1))⟩

theorem mi_star (N : Nat) (S : List Bool) (A : CM) (hA : MIn N S A) : MIn N S (cmStar A) :=
  fun i j hi hj => ⟨(hA j i hj hi).1, vi_neg (hA j i hj hi).2⟩

theorem vi_wM (N a b c d : Nat) (S : List Bool) (ha : Seeds.nthB S a = true) (hb : Seeds.nthB S b = true)
    (hc : Seeds.nthB S c = true) (hd : Seeds.nthB S d = true) : VarsIn (2 * N * N) S (PlaqW.wM N a b c d) := by
  have hP : MIn N S (plaqM N a b c d) :=
    mi_mul N S _ _ (mi_mul N S _ _ (mi_mul N S _ _ (fun i j hi hj => vi_link N a S ha i j hi hj)
      (fun i j hi hj => vi_link N b S hb i j hi hj)) (mi_star N S _ (fun i j hi hj => vi_link N c S hc i j hi hj)))
      (mi_star N S _ (fun i j hi hj => vi_link N d S hd i j hi hj))
  have hR : VarsIn (2 * N * N) S (rtrM N (plaqM N a b c d)) := vi_sumR _ N (fun i hi => (hP i i hi hi).1)
  exact vi_mul _ _ (vi_C _ S _) (vi_app hR hR)

end BlockDep

#print axioms BlockDep.valOf_block
#print axioms BlockDep.dep_blocks
#print axioms BlockDep.vi_wM
