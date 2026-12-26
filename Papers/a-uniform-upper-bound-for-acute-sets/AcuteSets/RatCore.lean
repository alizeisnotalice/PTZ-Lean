import AcuteSets.RawRat
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Exact rational comparison in the public 2612.05506v1 appendix

The finite rational part is kept separate from the analytic statements.
No external table is an axiom, and no native-decide/compiler oracle is
permitted. Every displayed block is a closed decidable equality.
-/
namespace AcuteSets.Certificate

def horner (r : ℚ) : ℕ → ℚ → ℚ
  | 0, s => s
  | n+1, s => horner r n (1+r*s/((n+1:ℕ):ℚ))

def P (r : ℚ) (n : ℕ) : ℚ := horner r n 1

def backward (v : ℚ) : ℕ → ℚ → ℚ
  | 0, x => x
  | n+1, x => backward v n (((n+1:ℕ):ℚ)/(v+x))

def mills (v : ℚ) : ℚ := 1/(v+backward v 20 0)

def t : ℚ := 1/40
def q : ℚ := 3/10
def δ : ℚ := 1/2000
def h : ℚ := t*q

def originalGrid : List (ℚ×ℚ) :=
  (List.range 81).map fun (i : ℕ) =>
    let r : ℚ := (i:ℚ)/10
    (1-(1+r)/P r 22,r*r/2)

/-- Grid entries are written literally to share the 81 identical Horner
computations. The equality below verifies every entry against P22. -/
def rawGrid : List (Raw×Raw) := [
  (⟨0,1,by decide⟩,⟨0,1,by decide⟩),
  (⟨3059008252792798364451183744194564888759,653796271702986718364451183744194564888759,by decide⟩,⟨1,200,by decide⟩),
  (⟨19118559955341835728712809527463887,1091049185658779335728712809527463887,by decide⟩,⟨1,50,by decide⟩),
  (⟨28471948382640445216037901602598262743,770838938227120445216037901602598262743,by decide⟩,⟨9,200,by decide⟩),
  (⟨67049915857067008241227255864,1089322622559716601594498740239,by decide⟩,⟨2,25,by decide⟩),
  (⟨233710556636536217117584951,2590910930896801718444944951,by decide⟩,⟨1,8,by decide⟩),
  (⟨30241317975295333937402938870683,248080189225295333937402938870683,by decide⟩,⟨9,50,by decide⟩),
  (⟨10281582260612549746130047756069890675323,65990073141718469746130047756069890675323,by decide⟩,⟨49,200,by decide⟩),
  (⟨18590550289861261500481518136,97226912343911230219963940011,by decide⟩,⟨8,25,by decide⟩),
  (⟨319562213182454356653600356033819686167,1404560121416694356653600356033819686167,by decide⟩,⟨81,200,by decide⟩),
  (⟨161469859587479520097,611070150698522592097,by decide⟩,⟨1,2,by decide⟩),
  (⟨571362944255679243956780413714828015343,1898400403261119243956780413714828015343,by decide⟩,⟨121,200,by decide⟩),
  (⟨17110390250609409545506872,50716577057765018676366247,by decide⟩,⟨18,25,by decide⟩),
  (⟨1183915731498064206080544256930294917278033,3172532403719985486080544256930294917278033,by decide⟩,⟨169,200,by decide⟩),
  (⟨4310640272410400959137462317864461,10560964620535400959137462317864461,by decide⟩,⟨49,50,by decide⟩),
  (⟨474646976402821115129703,1073437906205256084729703,by decide⟩,⟨9,8,by decide⟩),
  (⟨12027204127227458487815445486688,25316749314361903201407974783563,by decide⟩,⟨32,25,by decide⟩),
  (⟨203785548177658111319278840689846060000893,402138617785471231319278840689846060000893,by decide⟩,⟨289,200,by decide⟩),
  (⟨63205315679298277856790560376441,117665033491798277856790560376441,by decide⟩,⟨81,50,by decide⟩),
  (⟨2239656899163736227883253826373017387058439,3955236957350611107883253826373017387058439,by decide⟩,⟨361,200,by decide⟩),
  (⟨33015885265784,55582845806909,by decide⟩,⟨2,1,by decide⟩),
  (⟨648810065732833853925737958263537613,1045818306372833853925737958263537613,by decide⟩,⟨441,200,by decide⟩),
  (⟨129008478619408758203913509088936761,199879924946908758203913509088936761,by decide⟩,⟨121,50,by decide⟩),
  (⟨25005953121774254201120969482675851609614863,37369961127327938681120969482675851609614863,by decide⟩,⟨529,200,by decide⟩),
  (⟨1979618237136151378394151816,2862544417796876018286729941,by decide⟩,⟨72,25,by decide⟩),
  (⟨9356058520540607071685675,13127579119357031873809451,by decide⟩,⟨25,8,by decide⟩),
  (⟨25102665915560290376362238811953233,34264466135247790376362238811953233,by decide⟩,⟨169,50,by decide⟩),
  (⟨6384202913740317161672382920952581323143,8497093577143837161672382920952581323143,by decide⟩,⟨729,200,by decide⟩),
  (⟨188429697959000555567666556904,245057049059147326044961478779,by decide⟩,⟨98,25,by decide⟩),
  (⟨3145911722285340379888194243334688461608271,4005441690585863899888194243334688461608271,by decide⟩,⟨841,200,by decide⟩),
  (⟨918567048130460019,1146987660390300019,by decide⟩,⟨9,2,by decide⟩),
  (⟨203421104116140999586877555956227183756663581,249505133955022914466877555956227183756663581,by decide⟩,⟨961,200,by decide⟩),
  (⟨4948902542546046699523000452992,5971175249248696292876271937367,by decide⟩,⟨128,25,by decide⟩),
  (⟨107662746890717002849753829464523362143,127956313682397002849753829464523362143,by decide⟩,⟨1089,200,by decide⟩),
  (⟨309988028951026324634371101925987729,363342041995088824634371101925987729,by decide⟩,⟨289,50,by decide⟩),
  (⟨8740181932790189481486103,10114642792417166450190103,by decide⟩,⟨49,8,by decide⟩),
  (⟨8309434977939047950876505976,9503982163538851875437052851,by decide⟩,⟨162,25,by decide⟩),
  (⟨401799961162021285602049721202433576463816909,454627995367568846562049721202433576463816909,by decide⟩,⟨1369,200,by decide⟩),
  (⟨1875934283295973971683541146962319993,2101603888707223971683541146962319993,by decide⟩,⟨361,50,by decide⟩),
  (⟨14698202243107964026171231484185542543,16316566904867964026171231484185542543,by decide⟩,⟨1521,200,by decide⟩),
  (⟨106331551990530712,117050858247565087,by decide⟩,⟨8,1,by decide⟩),
  (⟨206967078185262373666788406639834299648160567,226075090557481704226788406639834299648160567,by decide⟩,⟨1681,200,by decide⟩),
  (⟨24406182487345481803495960413129,26470253424845481803495960413129,by decide⟩,⟨441,50,by decide⟩),
  (⟨768814178785505810927186908370348945417583509,828386217357719017967186908370348945417583509,by decide⟩,⟨1849,200,by decide⟩),
  (⟨356954670921827673774713974472,382300275220240473609919052597,by decide⟩,⟨242,25,by decide⟩),
  (⟨4048647328449301171195611,4312115337562372557819611,by decide⟩,⟨81,8,by decide⟩),
  (⟨2114232628574419028240086140086747911,2240342113951294028240086140086747911,by decide⟩,⟨529,50,by decide⟩),
  (⟨30044589115383541256160118699439130752975291,31687359409827737096160118699439130752975291,by decide⟩,⟨2209,200,by decide⟩),
  (⟨30048163765863098024437526304,31554331956401981233666041929,by decide⟩,⟨288,25,by decide⟩),
  (⟨4207294617984882531716796645986868866462867,4400635851042838371716796645986868866462867,by decide⟩,⟨2401,200,by decide⟩),
  (⟨85371996705834617575,88968799034722962151,by decide⟩,⟨25,2,by decide⟩),
  (⟨5304796844758476777700320950999422762311,5509703570462156777700320950999422762311,by decide⟩,⟨2601,200,by decide⟩),
  (⟨68835220419740378115187675553944,71272947643415927145491630632069,by decide⟩,⟨338,25,by decide⟩),
  (⟨11539550957364100835302213749910987439044721,11914217866623303395302213749910987439044721,by decide⟩,⟨2809,200,by decide⟩),
  (⟨29272971411778534034971779933711003,30144326896778534034971779933711003,by decide⟩,⟨729,50,by decide⟩),
  (⟨9280431393302937911552911853,9533684326074701973678991853,by decide⟩,⟨121,8,by decide⟩),
  (⟨1310507907267374542686275831032,1343292163167459515067867627907,by decide⟩,⟨392,25,by decide⟩),
  (⟨8781191290643613304482450859957386378957,8982562093556893304482450859957386378957,by decide⟩,⟨3249,200,by decide⟩),
  (⟨45627508676990616012183098958931631999,46586604499988428512183098958931631999,by decide⟩,⟨841,50,by decide⟩),
  (⟨1341822479058473004382783576541849247649704487,1367674495797357981022783576541849247649704487,by decide⟩,⟨3481,200,by decide⟩),
  (⟨13556921832,13796305207,by decide⟩,⟨18,1,by decide⟩),
  (⟨4931639858537023315182930308839383774153196541,5011443910209233460462930308839383774153196541,by decide⟩,⟨3721,200,by decide⟩),
  (⟨144576331666171194627408679603020202169,146720192917578069627408679603020202169,by decide⟩,⟨961,50,by decide⟩),
  (⟨52617025269236200296277864510035228873,53331941436916200296277864510035228873,by decide⟩,⟨3969,200,by decide⟩),
  (⟨3038423754443547913411887237273088,3076247844591545948365958282194963,by decide⟩,⟨512,25,by decide⟩),
  (⟨79497050478579590859087295691,80403666007141231436520895691,by decide⟩,⟨169,8,by decide⟩),
  (⟨818577733040173919698303306038183,827129258977673919698303306038183,by decide⟩,⟨1089,50,by decide⟩),
  (⟨1292127619606786447161020826106569936604690547,1304491627612340131641020826106569936604690547,by decide⟩,⟨4489,200,by decide⟩),
  (⟨89202968936540681581403482787992,89984706888725060682203043334867,by decide⟩,⟨578,25,by decide⟩),
  (⟨562128082331219880229116141497851708610127,566639389423351720229116141497851708610127,by decide⟩,⟨4761,200,by decide⟩),
  (⟨142696535625621036311,143745166042206559511,by decide⟩,⟨49,2,by decide⟩),
  (⟨1503494601586704670235123988938207972982197029,1513610608136703139355123988938207972982197029,by decide⟩,⟨5041,200,by decide⟩),
  (⟨345698811505608590499733017864,347828221706025632278297470989,by decide⟩,⟨648,25,by decide⟩),
  (⟨1272711178515159284564893807991000955578352953,1279887490854047087444893807991000955578352953,by decide⟩,⟨5329,200,by decide⟩),
  (⟨207696636861415162384709959531048562009,208768567487118599884709959531048562009,by decide⟩,⟨1369,50,by decide⟩),
  (⟨689628929576831741894175,692886352234956988128799,by decide⟩,⟨225,8,by decide⟩),
  (⟨535236622228736843595644819923192,537550186775484945306918013282567,by decide⟩,⟨722,25,by decide⟩),
  (⟨10451116758291326259914913580201937451739,10492453048636286259914913580201937451739,by decide⟩,⟨5929,200,by decide⟩),
  (⟨25468120980394196477957787327418359,25560283579769196477957787327418359,by decide⟩,⟨1521,50,by decide⟩),
  (⟨30217152977323003361525121056055826999276572221,30317189042095210445045121056055826999276572221,by decide⟩,⟨6241,200,by decide⟩),
  (⟨13881030083788576,13923066578914201,by decide⟩,⟨32,1,by decide⟩)
]

def grid : List (ℚ×ℚ) := rawGrid.map (fun (x,y) => (Raw.val x,Raw.val y))

set_option maxHeartbeats 0 in
theorem grid_exact : grid = originalGrid := by decide +kernel

def L (f : ℚ) : ℚ := max (max (f-1/2) (6*f/5-611/1000)) (7*f/5-373/500)

def c (f : ℚ) : ℚ := grid.foldl (fun m (x,y) => max m (x-(1-f)*y)) 0

/-- The initial zero in the fold is precisely the r=0 grid term. -/
theorem c_exact (f : ℚ) :
    c f = originalGrid.foldl (fun m (x,y) => max m (x-(1-f)*y)) 0 := by
  unfold c; rw [grid_exact]

def b (f : ℚ) : ℚ :=
  let z := (L f)^2/(6*(1+f+δ)^2)
  let v := max 0 (4*c f-f)/(2403/100)
  max (2*z/(4+z)) (v/2+3*v*v/8)

def K (b : ℚ) : ℚ :=
  if b=0 then 0 else
    let a := max 0 (b*(1-1/P (h/b) 12-h))
    let i := 19*a/50+a*a/(5*t)
    let o := max 0 (b*(3819-3815*mills (q+t/b))/10000)
    i+o

def term (j : ℕ) : ℤ := Rat.floor (10^8*K (b ((j:ℚ)/2000)))

def blockSum (first len : ℕ) : ℤ := ((List.range' first len).map term).sum

theorem blockSum_append (first m n : ℕ) :
    blockSum first (m+n) = blockSum first m + blockSum (first+m) n := by
  unfold blockSum
  rw [←List.range'_append_1,List.map_append,List.sum_append]

/- Raw exact evaluation mirrors the rational manuscript definitions. The
unreduced arithmetic has a fully proved interpretation in ℚ. This removes
expensive repeated gcd normalization but does not replace the grid maximum,
Horner polynomial, Mills recurrence, or floors by a numerical oracle. -/

def rawHorner (r : Raw) : ℕ → Raw → Raw
  | 0, s => s
  | n+1, s => rawHorner r n (1+r*s/Raw.ofN (n+1))

theorem rawHorner_val (r : Raw) (n : ℕ) (s : Raw) :
    Raw.val (rawHorner r n s)=horner (Raw.val r) n (Raw.val s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [rawHorner,horner,ih]

def rawP (r : Raw) (n : ℕ) := rawHorner r n 1
@[simp] theorem rawP_val (r : Raw) (n : ℕ) : Raw.val (rawP r n)=P (Raw.val r) n := by
  unfold rawP P; rw [rawHorner_val]; simp

def rawBackward (v : Raw) : ℕ → Raw → Raw
  | 0, x => x
  | n+1, x => rawBackward v n (Raw.ofN (n+1)/(v+x))

theorem rawBackward_val (v : Raw) (n : ℕ) (x : Raw) :
    Raw.val (rawBackward v n x)=backward (Raw.val v) n (Raw.val x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [rawBackward,backward,ih]

def rawMills (v : Raw) := (1:Raw)/(v+rawBackward v 20 0)
@[simp] theorem rawMills_val (v : Raw) : Raw.val (rawMills v)=mills (Raw.val v) := by
  unfold rawMills mills; simp [rawBackward_val]

def rawt : Raw := 1/40
def rawq : Raw := 3/10
def rawδ : Raw := 1/2000
def rawh : Raw := rawt*rawq
@[simp] theorem rawt_val : Raw.val rawt=t := by simp [rawt,t]
@[simp] theorem rawq_val : Raw.val rawq=q := by simp [rawq,q]
@[simp] theorem rawδ_val : Raw.val rawδ=δ := by simp [rawδ,δ]
@[simp] theorem rawh_val : Raw.val rawh=h := by simp [rawh,h]

def rawL (f : Raw) := Raw.maxR (Raw.maxR (f-1/2) (6*f/5-611/1000)) (7*f/5-373/500)
@[simp] theorem rawL_val (f : Raw) : Raw.val (rawL f)=L (Raw.val f) := by
  simp [rawL,L]

def rawc (f : Raw) : Raw := rawGrid.foldl (fun m (x,y) => Raw.maxR m (x-(1-f)*y)) 0

theorem fold_raw_val (l : List (Raw×Raw)) (f m : Raw) :
    Raw.val (l.foldl (fun m (x,y) => Raw.maxR m (x-(1-f)*y)) m) =
      (l.map fun (x,y) => (Raw.val x,Raw.val y)).foldl
        (fun m (x,y) => max m (x-(1-Raw.val f)*y)) (Raw.val m) := by
  induction l generalizing m with
  | nil => rfl
  | cons xy l ih =>
    obtain ⟨x,y⟩ := xy
    simp only [List.foldl_cons,List.map_cons]
    rw [ih]
    simp

@[simp] theorem rawc_val (f : Raw) : Raw.val (rawc f)=c (Raw.val f) := by
  rw [rawc,fold_raw_val]
  simp [c,grid]

def rawb (f : Raw) : Raw :=
  let z := (rawL f)^2/(6*(1+f+rawδ)^2)
  let v := Raw.maxR 0 (4*rawc f-f)/(2403/100)
  Raw.maxR (2*z/(4+z)) (v/2+3*v*v/8)
@[simp] theorem rawb_val (f : Raw) : Raw.val (rawb f)=b (Raw.val f) := by
  simp [rawb,b]

def rawK (b : Raw) : Raw :=
  if b.n=0 then 0 else
    let a := Raw.maxR 0 (b*(1-1/rawP (rawh/b) 12-rawh))
    let i := 19*a/50+a*a/(5*rawt)
    let o := Raw.maxR 0 (b*(3819-3815*rawMills (rawq+rawt/b))/10000)
    i+o
@[simp] theorem rawK_val (b : Raw) : Raw.val (rawK b)=K (Raw.val b) := by
  by_cases hz : b.n=0
  · have hq : Raw.val b=0 := (Raw.val_eq_zero_iff b).mpr hz
    simp [rawK,K,hz,hq]
  · have hq : Raw.val b≠0 := fun h => hz ((Raw.val_eq_zero_iff b).mp h)
    simp [rawK,K,hz,hq]

def rawTerm (j : ℕ) : ℤ := Raw.floor ((10:Raw)^8*rawK (rawb (Raw.ofN j/2000)))

theorem rawTerm_exact (j : ℕ) : rawTerm j=term j := by
  unfold rawTerm term
  rw [←Raw.val_floor]
  simp

def rawBlockSum (first len : ℕ) : ℤ := ((List.range' first len).map rawTerm).sum

theorem blockSum_raw (first len : ℕ) : blockSum first len=rawBlockSum first len := by
  unfold blockSum rawBlockSum
  have he : rawTerm=term := funext rawTerm_exact
  rw [he]

/- These narrow blocks make reduction resource-bounded and allow
independent per-block replay. Their right sides agree with the appendix
when collected into the ten original blocks. -/

end AcuteSets.Certificate
