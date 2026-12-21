import R09Cap74Freeze
import FreezeTest
import R09Cap74
import R09Cap74Apply
open R09 Real
set_option pp.universes true
set_option pp.proofs true
set_option pp.maxSteps 5000000
set_option pp.deepTerms true
#check (@R09.zero_entropy :  K 0 = 0)
#check R09.zero_entropy
#print R09.zero_entropy
#print axioms R09.zero_entropy
#check (@R09.coarseK :  0 ≤ K0 ∧ K0 ≤ 45/100)
#check R09.coarseK
#print R09.coarseK
#print axioms R09.coarseK
#check (@R09.simultaneous : ∀ (m r : ℝ) (_hm : win m) (_hr : 26/100 ≤ r) (_hr' : r ≤ 28/100),
    1/2-18/100 < X r ∧ legal m false (18/100) (X r) 0 ∧
    count r (base false (18/100) (X r)) 0 = r ∧
    cost m r false (18/100) (X r) 0 = peak m r)
#check R09.simultaneous
#print R09.simultaneous
#print axioms R09.simultaneous
#check (@R09.legal_saturated :
    legal mu false (18/100) (X rate) 0 ∧ count rate (base false (18/100) (X rate)) 0 = rate ∧
    cost mu rate false (18/100) (X rate) 0 = peak mu rate)
#check R09.legal_saturated
#print R09.legal_saturated
#print axioms R09.legal_saturated
#check (@R09.excluded :
    box mu (18/100) (319999/1000000) 0 ∧
    1/2-(18:ℝ)/100 - 1/1000000 ≤ 319999/1000000 ∧
    ¬legal mu false (18/100) (319999/1000000) 0 ∧ legal mu false (18/100) (32/100) 0 ∧
    legal mu true (18/100) (319999/1000000) 0)
#check R09.excluded
#print R09.excluded
#print axioms R09.excluded
#check (@R09.seam :
    legal mu false (1/4) (1/4) (mu-1/8) ∧ S mu (1/4) (mu-1/8) = 0 ∧
    K (S mu (1/4) (mu-1/8)) = 0 ∧ 0 < S mu (1/4) (mu-1/8-1/1000000))
#check R09.seam
#print R09.seam
#print axioms R09.seam
#check (@R09.terminal :
    legal mu true (1/4) (1/4) mu ∧ save true (1/4) (1/4) mu = mu ∧
    S mu (1/4) mu = 0 ∧ K (S mu (1/4) mu) = 0 ∧
    (2*(mu-mu)-1/4)/(2*(mu-mu)+1/4) < 0)
#check R09.terminal
#print R09.terminal
#print axioms R09.terminal
#check (@R09.twist :
    legal mu true (1/6) (3/10) 0 ∧ 0 < S mu (3/10) 0 ∧
    S mu (3/10) (save true (1/6) (3/10) 0) = 0 ∧
    legal mu true (1/6) (1/2) 0 ∧ mu < save true (1/6) (1/2) 0 ∧
    S mu (1/2) (save true (1/6) (1/2) 0) = 0)
#check R09.twist
#print R09.twist
#print axioms R09.twist
#check (@R09.full_eq :  full mu rate = budget mu rate)
#check R09.full_eq
#print R09.full_eq
#print axioms R09.full_eq
#check (@R09.slopes : ∀ (q m : ℝ),
    (full mu q ≤ budget mu q ↔ rate ≤ q) ∧
    (full m rate ≤ budget m rate ↔ m ≤ mu))
#check R09.slopes
#print R09.slopes
#print axioms R09.slopes
#check (@R09.consumer : ∀ (_h : Target),  Result)
#check R09.consumer
#print R09.consumer
#print axioms R09.consumer
#check (@R09.support : ∀ (A B : ℝ) (_a : 0 < A) (_b : 0 < B),
    (entropy B - entropy A) * log 2 ≤ (B-A) * log ((1+A)/A))
#check (@R09.entropy_mono : ∀ {A B : ℝ} (_ha : 0 ≤ A) (_hab : A ≤ B) (_hb : B ≤ 1),
    entropy A ≤ entropy B)
#check (@R09.v_sq : ∀ {x : ℝ} (_h : 0 ≤ x) (_u : x ≤ 6/10),  (v x)^2 = 1 - x^2)
#check (@R09.v_range : ∀ {x : ℝ} (_h : 0 ≤ x) (_u : x ≤ 6/10),  8/10 ≤ v x ∧ v x ≤ 1)
#check (@R09.K_mono : ∀ {x y : ℝ} (_h : 0 ≤ x) (_u : x ≤ y) (_w : y ≤ 6/10),  K x ≤ K y)
#check (@R09.secant : ∀ {s z r : ℝ} (_lz : 2/10 ≤ z) (_uz : z ≤ 3/10) (_h : z ≤ s)
    (_us : s ≤ 53/100) (_hs : s+z ≤ 776/1000) (_lr : 0 ≤ r) (_ur : r ≤ 261/1000),
    r * (K s - K z) ≤ (s-z)/2)
#check R09.secant
#print R09.secant
#print axioms R09.secant
#check (@R09.log_box : ∀ {l x u L U : ℝ} (n : ℕ) (_p : 0 < l) (_a : l ≤ x) (_b : x ≤ u)
    (_h : L ≤ log (2^n*l) ∧ log (2^n*l) ≤ U),
    L - n * (693147181/1000000000) ≤ log x ∧
    log x ≤ U - n * (693147180/1000000000) + (u/l-1))
#check (@R09.energy_box : ∀ {B l u P Q R T : ℝ} (_p : 0 < l) (_a : l ≤ B) (_b : B ≤ u)
    (_h : P ≤ log (1+B) ∧ log (1+B) ≤ Q) (_g : R ≤ log B ∧ log B ≤ T)
    (_hp : 0 ≤ P) (_ht : T ≤ 0),
    (1+l)*P + l*(-T) ≤ entropy B * log 2 ∧ entropy B * log 2 ≤ (1+u)*Q + u*(-R))
#check (@R09.half_bound : ∀ {s : ℝ} (_lo : (1/2) ≤ s) (_hi : s ≤ (1/2)),
    (20070677/50000000) ≤ K s ∧ K s ≤ (8028271/20000000))
#check (@R09.sharpK :  (20070677/50000000) ≤ K0 ∧ K0 ≤ (8028271/20000000))
#check R09.sharpK
#print R09.sharpK
#print axioms R09.sharpK
#check (@R09.left_bound : ∀ {s : ℝ} (_lo : (76544033/312500000) ≤ s) (_hi : s ≤ (97976363/400000000)),
    (1169761/10000000) ≤ K s ∧ K s ≤ (2924403/25000000))
#check (@R09.left_energy :
    (1169761/10000000) ≤ K (S (270287/1000000) (X (520287/2000000)) 0) ∧ K (S (270287/1000000) (X (520287/2000000)) 0) ≤ (2924403/25000000))
#check R09.left_energy
#print R09.left_energy
#print axioms R09.left_energy
#check (@R09.right_bound : ∀ {s : ℝ} (_lo : (1224727393/5000000000) ≤ s) (_hi : s ≤ (1224727403/5000000000)),
    (584899/5000000) ≤ K s ∧ K s ≤ (11697981/100000000))
#check (@R09.right_energy :
    (584899/5000000) ≤ K (S (27029/100000) (X (52029/200000)) 0) ∧ K (S (27029/100000) (X (52029/200000)) 0) ≤ (11697981/100000000))
#check R09.right_energy
#print R09.right_energy
#print axioms R09.right_energy
#check (@R09.fixed_slack :
    328/100000000 < budget mu rate - peak mu rate ∧
    budget mu rate - peak mu rate < 330/100000000)
#check R09.fixed_slack
#print R09.fixed_slack
#print axioms R09.fixed_slack
#check (@R09.left_sign :  budget bottom low < peak bottom low)
#check R09.left_sign
#print R09.left_sign
#print axioms R09.left_sign
#check (@R09.rect_data : ∀ {m r : ℝ} (_ml : bottom ≤ m) (_mh : m ≤ mu)
    (_rl : low ≤ r) (_rh : r ≤ rate),
    32785/100000 < X r ∧ X r < 328/1000 ∧
    244/1000 ≤ S m (X r) 0 ∧ S m (X r) 0 ≤ 246/1000 ∧
    S m (X r) 0 * (2*m+X r) = 2*m-X r)
#check (@R09.S_range : ∀ {m x u : ℝ} (_hm : m ≤ mu) (_hx : 1/6 ≤ x) (_hu : 0 ≤ u),
    0 ≤ S m x u ∧ S m x u ≤ 53/100)
#check (@R09.inverse_S : ∀ {m x u : ℝ} (_hx : 1/6 ≤ x) (_h : 0 < S m x u),
    2*(m-u)*(1-S m x u) = x*(1+S m x u))
#check (@R09.small_offset : ∀ {m x u s z : ℝ} (_hm : m ≤ mu) (_hx : 1/6 ≤ x)
    (_lz : 244/1000 ≤ z) (_us : s ≤ 53/100) (_hs : 2*(m-u)*(1-s) = x*(1+s))
    (_branch : 1/3 ≤ s ∨ x ≤ 27/100),
    (s-z)/2 ≤ 3223/10000-x-u)
#check (@R09.deficit : ∀ {m r a x t : ℝ} {l : Bool}
    (_ml : bottom ≤ m) (_mh : m ≤ mu) (_rl : low ≤ r) (_rh : r ≤ rate)
    (_ok : legal m l a x t) (_more : S m (X r) 0 < S m x (save l a x t)),
    (S m x (save l a x t) - S m (X r) 0)/2 ≤ r*(1-K0) - base l a x - t)
#check (@R09.rectangle : ∀ {m r : ℝ} (_ml : bottom ≤ m) (_mh : m ≤ mu) (_rl : low ≤ r) (_rh : r ≤ rate)
    (l : Bool) (a x t : ℝ) (_ok : legal m l a x t),  cost m r l a x t ≤ peak m r)
#check R09.rectangle
#print R09.rectangle
#print axioms R09.rectangle
#check (@R09.fixed :  Target)
#check R09.fixed
#print R09.fixed
#print axioms R09.fixed
#check (@R09.K_ceiling : ∀ {s : ℝ} (_hs : 0 ≤ s) (_hu : s ≤ 53/100),  K s ≤ 56/100)
#check (@R09.higher_rate : ∀ (q : ℝ) (_h : rate < q),
    full mu q < budget mu q ∧ ∀ (l : Bool) (a x t : ℝ), legal mu l a x t →
      cost mu q l a x t + (44/100)*(q-rate) < budget mu q)
#check R09.higher_rate
#print R09.higher_rate
#print axioms R09.higher_rate
#check (@R09.root_exists :  ∃ r : ℝ, low < r ∧ r < rate ∧ crossing r)
#check R09.root_exists
#print R09.root_exists
#print axioms R09.root_exists
#check (@R09.in_band : ∀ {q : ℝ} (_hw : win (2*q-1/4)),  band (X q))
#check (@R09.win_cos : ∀ {m x : ℝ} (_w : win m) (_h : band x),
    2/10 ≤ S m x 0 ∧ S m x 0 ≤ 3/10 ∧ S m x 0 * (2*m+x) = 2*m-x)
#check (@R09.window_slope : ∀ {m n x r : ℝ} (_wm : win m) (_wn : win n) (_h : m < n)
    (_bx : band x) (_lr : 0 ≤ r) (_ur : r ≤ 261/1000),
    margin m r x < margin n r x)
#check R09.window_slope
#print R09.window_slope
#print axioms R09.window_slope
#check (@R09.rate_slope : ∀ {m q r x : ℝ} (_w : win m) (_b : band x) (_h : q ≤ r),
    margin m q x ≤ margin m r x)
#check R09.rate_slope
#print R09.rate_slope
#print axioms R09.rate_slope
#check (@R09.moving_slope : ∀ {m q r : ℝ} (_w : win m) (_bq : band (X q)) (_br : band (X r))
    (_p : 0 ≤ q) (_h : q ≤ r),  margin m q (X q) ≤ margin m r (X r))
#check (@R09.crossing_unique : ∀ {r q : ℝ} (_l : low < r) (_u : r < rate)
    (_cr : crossing r) (_cq : crossing q),  q = r)
#check R09.crossing_unique
#print R09.crossing_unique
#print axioms R09.crossing_unique
#check (@R09.primitive_cost : ∀ {r m q : ℝ} (_h : q ≤ r),
    cost m q false (18/100) (X r) 0 = q + q*K (S m (X r) 0))
#check (@R09.obstruction :  Obstruction)
#check R09.obstruction
#print R09.obstruction
#print axioms R09.obstruction
#check (@R09.off_maximum : ∀ {m r : ℝ} (_ml : bottom ≤ m) (_mh : m ≤ mu) (_rl : low ≤ r) (_rh : r ≤ rate),
    IsGreatest (off m r) (peak m r) ∧
    ∀ a : ℝ, 18/100 ≤ a → a ≤ 1/4 → legal m false a (X r) 0 ∧
      cost m r false a (X r) 0 = peak m r)
#check R09.off_maximum
#print R09.off_maximum
#print axioms R09.off_maximum
#check (@R09.deletion :
    ∃ r : ℝ, low < r ∧ r < rate ∧ crossing r ∧ reduced (2*r-1/4) r ∧
      ∀ m q : ℝ, win m → reduced m q → r ≤ q ∧ (q = r → m = 2*r-1/4))
#check R09.deletion
#print R09.deletion
#print axioms R09.deletion
#check (@R09.applied :  Result)
#check R09.applied
#print R09.applied
#print axioms R09.applied
#check (@R09.exactComparison :
    Result ∧ IsGreatest (off mu rate) (peak mu rate) ∧
    (∀ q : ℝ, rate < q → full mu q < budget mu q ∧
      ∀ (l : Bool) (a x t : ℝ), legal mu l a x t →
        cost mu q l a x t + (44/100)*(q-rate) < budget mu q) ∧
    Obstruction ∧
    (∃ r : ℝ, low < r ∧ r < rate ∧ crossing r ∧ reduced (2*r-1/4) r ∧
      ∀ m q : ℝ, win m → reduced m q → r ≤ q ∧ (q = r → m = 2*r-1/4)))
#check R09.exactComparison
#print R09.exactComparison
#print axioms R09.exactComparison
#print R09.Target
#print R09.Result
#print R09.Obstruction
#print R09.reduced
#print R09.legal
#print R09.base
#print R09.save
#print R09.cost
#print R09.S
#print R09.K
#print R09.beta
#print R09.entropy
#check (consumer fixed : Result)
#check (applied : Result)
#check (obstruction : Obstruction)
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let inherited : List Name := []
  let modules : List Name := [`R09Cap74Freeze, `FreezeTest, `R09Cap74, `R09Cap74Apply]
  let owners : List (Name × Name × Bool) := [
    (`R09Cap74Freeze, `R09.mu, false),
    (`R09Cap74Freeze, `R09.rate, false),
    (`R09Cap74Freeze, `R09.win, false),
    (`R09Cap74Freeze, `R09.v, false),
    (`R09Cap74Freeze, `R09.beta, false),
    (`R09Cap74Freeze, `R09.entropy, false),
    (`R09Cap74Freeze, `R09.K, false),
    (`R09Cap74Freeze, `R09.K0, false),
    (`R09Cap74Freeze, `R09.S, false),
    (`R09Cap74Freeze, `R09.save, false),
    (`R09Cap74Freeze, `R09.base, false),
    (`R09Cap74Freeze, `R09.box, false),
    (`R09Cap74Freeze, `R09.legal, false),
    (`R09Cap74Freeze, `R09.count, false),
    (`R09Cap74Freeze, `R09.cost, false),
    (`R09Cap74Freeze, `R09.full, false),
    (`R09Cap74Freeze, `R09.budget, false),
    (`R09Cap74Freeze, `R09.X, false),
    (`R09Cap74Freeze, `R09.peak, false),
    (`R09Cap74Freeze, `R09.planar, false),
    (`R09Cap74Freeze, `R09.fits, false),
    (`R09Cap74Freeze, `R09.Target, false),
    (`R09Cap74Freeze, `R09.Result, false),
    (`R09Cap74Freeze, `R09.crossing, false),
    (`R09Cap74Freeze, `R09.Obstruction, false),
    (`R09Cap74Freeze, `R09.zero_entropy, true),
    (`R09Cap74Freeze, `R09.coarseK, true),
    (`R09Cap74Freeze, `R09.simultaneous, true),
    (`R09Cap74Freeze, `R09.legal_saturated, true),
    (`R09Cap74Freeze, `R09.excluded, true),
    (`R09Cap74Freeze, `R09.seam, true),
    (`R09Cap74Freeze, `R09.terminal, true),
    (`R09Cap74Freeze, `R09.twist, true),
    (`R09Cap74Freeze, `R09.full_eq, true),
    (`R09Cap74Freeze, `R09.slopes, true),
    (`R09Cap74Freeze, `R09.consumer, true),
    (`R09Cap74, `R09.support, true),
    (`R09Cap74, `R09.entropy_mono, true),
    (`R09Cap74, `R09.v_sq, true),
    (`R09Cap74, `R09.v_range, true),
    (`R09Cap74, `R09.K_mono, true),
    (`R09Cap74, `R09.secant, true),
    (`R09Cap74, `R09.log_box, true),
    (`R09Cap74, `R09.energy_box, true),
    (`R09Cap74, `R09.half_bound, true),
    (`R09Cap74, `R09.sharpK, true),
    (`R09Cap74, `R09.left_bound, true),
    (`R09Cap74, `R09.left_energy, true),
    (`R09Cap74, `R09.right_bound, true),
    (`R09Cap74, `R09.right_energy, true),
    (`R09Cap74, `R09.low, false),
    (`R09Cap74, `R09.bottom, false),
    (`R09Cap74, `R09.fixed_slack, true),
    (`R09Cap74, `R09.left_sign, true),
    (`R09Cap74, `R09.rect_data, true),
    (`R09Cap74, `R09.S_range, true),
    (`R09Cap74, `R09.inverse_S, true),
    (`R09Cap74, `R09.small_offset, true),
    (`R09Cap74, `R09.deficit, true),
    (`R09Cap74, `R09.rectangle, true),
    (`R09Cap74, `R09.fixed, true),
    (`R09Cap74, `R09.K_ceiling, true),
    (`R09Cap74, `R09.higher_rate, true),
    (`R09Cap74, `R09.defect, false),
    (`R09Cap74, `R09.root_exists, true),
    (`R09Cap74, `R09.band, false),
    (`R09Cap74, `R09.in_band, true),
    (`R09Cap74, `R09.win_cos, true),
    (`R09Cap74, `R09.margin, false),
    (`R09Cap74, `R09.window_slope, true),
    (`R09Cap74, `R09.rate_slope, true),
    (`R09Cap74, `R09.moving_slope, true),
    (`R09Cap74, `R09.crossing_unique, true),
    (`R09Cap74, `R09.primitive_cost, true),
    (`R09Cap74, `R09.obstruction, true),
    (`R09Cap74, `R09.off, false),
    (`R09Cap74, `R09.off_maximum, true),
    (`R09Cap74, `R09.reduced, false),
    (`R09Cap74, `R09.deletion, true),
    (`R09Cap74Apply, `R09.applied, true),
    (`R09Cap74Apply, `R09.exactComparison, true)]
  let heads : List Name := [`R09.zero_entropy, `R09.coarseK, `R09.simultaneous, `R09.legal_saturated, `R09.excluded, `R09.seam, `R09.terminal, `R09.twist, `R09.full_eq, `R09.slopes, `R09.consumer, `R09.secant, `R09.sharpK, `R09.left_energy, `R09.right_energy, `R09.fixed_slack, `R09.left_sign, `R09.rectangle, `R09.fixed, `R09.higher_rate, `R09.root_exists, `R09.window_slope, `R09.rate_slope, `R09.crossing_unique, `R09.obstruction, `R09.off_maximum, `R09.deletion, `R09.applied, `R09.exactComparison]
  let required := inherited ++ modules
  let expected := owners.map (fun p => p.2.1)
  unless required.eraseDups.length == required.length && expected.eraseDups.length == expected.length
      && heads.eraseDups.length == heads.length do throwError "DUPLICATE_EXPECTED"
  unless (env.getModuleIdx? `Mathlib).isSome do throwError "MISSING_MODULE Mathlib"
  IO.println s!"RUNTIME_BASE=Mathlib ALLOWED_AXIOMS={allowed}"
  let mut mods : List (Name × Nat) := []
  for m in required do
    let some i := env.getModuleIdx? m | throwError "MISSING_MODULE {m}"
    unless env.header.moduleNames[i]? == some m do throwError "BAD_MODULE_INDEX {m}"
    mods := (m,i) :: mods
  for (m,n,thm) in owners do
    unless required.contains m do throwError "OMITTED_MODULE {m}"
    let some i := env.getModuleIdxFor? n | throwError "UNRESOLVED {n}"
    unless env.header.moduleNames[i]? == some m do throwError "BAD_OWNER {m} {n}"
    let some ci := env.find? n | throwError "MISSING_NAME {n}"
    match ci with
    | .thmInfo _ => unless thm do throwError "WRONG_KIND {n}"
    | .defnInfo _ => if thm then throwError "WRONG_KIND {n}"
    | _ => throwError "UNEXPECTED_KIND {n}"
  for n in heads do
    unless expected.contains n do throwError "UNOWNED_HEADLINE {n}"
  let mut bad : Nat := 0
  let mut total := 0
  let mut bases : List Name := []
  for (m,i) in mods.reverse do
    let some md := env.header.moduleData[i]? | throwError "MISSING_DATA {m}"
    let mut nh := 0
    let mut seen : List Name := []
    for ci in md.constants do
      let n := ci.name
      unless env.getModuleIdxFor? n == some i do throwError "WRONG_INDEX {n}"
      if seen.contains n then throwError "DUPLICATE_NAME {n}"
      seen := n :: seen
      if heads.contains n then nh := nh + 1
      let ax ← Lean.collectAxioms n
      IO.println s!"DECL {m} {n} AXIOMS={ax} DIRECT={ci.getUsedConstantsAsSet.toList}"
      total := total + 1
      for x in ax do
        if !bases.contains x then bases := x :: bases
        if !allowed.contains x then
          bad := bad + 1
          IO.println s!"BAD_AXIOMS {m} {n} {x}"
    for (owner,n,_) in owners do
      if owner == m && !seen.contains n then throwError "MISSING_NAME {n}"
    if ! ([`FreezeTest, `R09Cap74Audit] : List Name).contains m && nh == 0 then throwError "EMPTY_HEADLINES {m}"
    IO.println s!"MODULE {m} IDX={i} DECLS={seen.length} HEADS={nh}"
  IO.println s!"CORE={inherited.length}/0 NEW={mods.length}/{modules.length} CHECKED={total} EXPECTED={expected.length} HEADS={heads.length} BASES={bases} BAD_AXIOMS={bad}"
  if bad != 0 then throwError "BAD_AXIOMS {bad}"
