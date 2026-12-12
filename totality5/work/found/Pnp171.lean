/-
  T330 piece 171. found/Pnp171 -- the layer induction closes (proof complexity ladder, step 3:
  bounded-depth Frege).

  Let d be a Tait derivation of the empty sequent from the pigeonhole sequents phpH cd (N + 1
  pigeons, N holes), and RL a list of formulas of depth <= D, closed under members, containing
  the formulas need d and the lines orL G of the pigeonhole sequents. Suppose a schedule
  Ls, ms, qs with 4K <= ms j at every level and the union bound of good_exists at every level
  (|RL| * stuff < qs j ^ t). Then build gives restrictions rs 0, ..., rs D, at level D the
  evaluation Tv D is good on RL (tv_e1, tv_kc, tv_kcomp), the pigeonhole sequents are true
  (hyp_tr2 with free_D, litok_D) and every node is Ok, which contradicts tv_no_refutation:
  php_no_refutation.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp170

namespace Found.Pnp171

open Found.Pnp124 (rng)
open Found.Pnp132 (Fm depth TD)
open Found.Pnp134 (LineOk Tr)
open Found.Pnp135 (phpH)
open Found.Pnp151 (codeM codeA)
open Found.Pnp161 (Tv)
open Found.Pnp162 (dist_pgU dist_hlU)
open Found.Pnp163 (wf_tree)
open Found.Pnp164 (e3_e4)
open Found.Pnp166 (hyp_tr2)
open Found.Pnp167 (tv_e1 tv_kc tv_kcomp free_D litok_D)
open Found.Pnp168 (Good need tv_no_refutation)
open Found.Pnp170 (Cond build c_inj c_dc c_hl ht_ok)

theorem php_no_refutation (N D K t : Nat) (Ls ms qs : Nat -> Nat) (cd : Nat -> Nat -> Nat)
    (dc : Nat -> Option (Nat × Nat))
    (hdcR : forall v i j, dc v = some (i, j) -> i < N + 1)
    (hcd : forall i j, i < N + 1 -> j < N -> dc (cd i j) = some (i, j))
    (RL : List Fm)
    (hRo : forall l B, Fm.orL l ∈ RL -> B ∈ l -> B ∈ RL)
    (hRa : forall l B, Fm.andL l ∈ RL -> B ∈ l -> B ∈ RL)
    (hdep : forall A, A ∈ RL -> depth A <= D)
    (hK : 1 <= K)
    (hlm : forall j, j <= D -> Ls j + ms j = N) (hroom : forall j, j <= D -> K + K + K + K <= ms j)
    (hL0 : Ls 0 = 0) (hq : forall j, j < D -> Ls j + qs j = Ls (j + 1) + 1)
    (hD : forall j, j < D -> (ms (j + 1) + 1) * ms (j + 1) <= qs j) (hq1 : forall j, j < D -> 1 <= qs j)
    (hKt : t + t <= K + 1)
    (hsm : forall j, j < D -> RL.length * ((ms (j + 1) + 1) * (((ms (j + 1) + 1) * ms (j + 1)) ^ t *
      ((codeM K (t + t)).length * (codeA (K + K + (ms (j + 1) + 1 + ms (j + 1))) (t + t)).length))) < qs j ^ t)
    (d : TD (phpH cd (rng (N + 1)) (rng N)) [])
    (hneed : forall A, A ∈ need d -> A ∈ RL)
    (hhyp : forall G, G ∈ phpH cd (rng (N + 1)) (rng N) -> Fm.orL G ∈ RL) : False := by
  have r3 : forall j, j <= D -> K + (K + K) <= ms j := fun j hj =>
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc K K K).symm) (Nat.le_add_right _ K)) (hroom j hj)
  have ⟨rs, C⟩ := build N dc K RL Ls ms D hdcR hRo hRa hK hlm r3 hL0 t qs hq hD hq1 hKt hsm D (Nat.le_refl D)
  have hinj := c_inj N dc K RL Ls rs D C
  have hdc := c_dc N dc K RL Ls hdcR rs D C
  have hl := c_hl N dc K RL Ls ms rs D C hlm D (Nat.le_refl D)
  have HT := ht_ok N dc K RL Ls ms rs D C hdcR hRo hRa hK hlm r3 D (Nat.le_refl D)
  have hk4 : K + K + K + K <= (Found.Pnp153.HlU N (rs D)).length := Nat.le_trans (hroom D (Nat.le_refl D)) hl.1
  have hk2 : K + 2 <= (Found.Pnp153.HlU N (rs D)).length :=
    Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hK hK) K)
      (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc K K K).symm) (Nat.le_add_right _ K))) hk4
  have good : forall A, A ∈ RL -> Good (Found.Pnp153.PgU N (rs D)) (Found.Pnp153.HlU N (rs D)) K (Tv N rs dc D) A :=
    fun A hA =>
      have hw := wf_tree N rs dc D hinj C.c2 hdc D (Nat.le_refl D) A (hdep A hA)
      have hh := HT A hA (hdep A hA)
      And.intro (tv_e1 N rs dc D _ _ K A hw hh) (And.intro (tv_kc N rs dc D _ _ K A hw hh)
        (tv_kcomp N rs dc D _ _ (dist_pgU N (rs D)) (dist_hlU N (rs D)) hl.2 K A hw hh))
  have hH : forall G, G ∈ phpH cd (rng (N + 1)) (rng N) -> Tr (Tv N rs dc D) G :=
    hyp_tr2 cd (free_D N (rs D) (hinj D (Nat.le_refl D))) (litok_D N rs dc D hinj C.c2 hdc cd hcd) hk2
      (fun G hG =>
        have g := good _ (hhyp G hG)
        have e := e3_e4 N rs dc D hinj C.c2 hdc G (hdep _ (hhyp G hG))
        And.intro g.2.1 (And.intro g.2.2 e))
  exact tv_no_refutation N rs dc D hinj C.c2 hdc _ _ K _ hk4 hH d
    (fun A hA => And.intro (good A (hneed A hA)) (hdep A (hneed A hA)))

end Found.Pnp171

#print axioms Found.Pnp171.php_no_refutation
