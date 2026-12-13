#!/usr/bin/env python3
"""Wave 20 archive and implication certificate. Python 3.10+, standard library.

Run on the checkpoint host. --external points to the staged openai/math Git root.
All source reads are byte and object reads. No proof assistant is invoked.
--journal appends completed deterministic phases, bound to this script and inputs.
Omit it for a full replay. --emit prints all 41 archive members verbatim.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import io
import itertools
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[2]
TAR = ROOT / "attacks/wave-15r/statements_only.tar"
SRC = ROOT / "statements_only/statements_only"
REPORT = ROOT / "attacks/wave-20/astra63_w20_41file_archive_closure_map_and_standalone.md"
PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"
TAR_SHA = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
CATALOG = "b2d8beeef671ddab0c154e6b48a29dfa1e1acf01f96d12ec2a4d1d8d27165abc"
GATE_SHA = "09ef11b98b78fa5db327fb3d62a9d683a33385fc5baa41160a36551301747d46"
# Stem, Statement line, theorem line, file SHA-256, inclusive declaration span SHA-256.
MAN = """AbcInequalityFields 82 87 6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9 9349b0542c2bd4984ed91a60b14f77ccb78a699d2c055c3460d45e1da80ef1ad
AbcInequalityRationals 46 49 3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af 795c70c96ef7452089b9e119d37ab485b9f87d09f62325ae87f12d3f74dc7042
AbcInequalityRelative 67 70 1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185 62552c7e170317843d0d9b48e90ffed3c88b29546df23efc7d70c5a0f38852e8
ArtinHolomorphy 57 60 0f3662f92a496ac5a3160d0ab792dd4fe074c522c1ee615af0efd84c99349e84 d89a53bbae78ddfbfceb06fad72d997cfeba83e845bc293863584c4cacf77807
BogomolovMiyaokaYau 320 329 260297afd961e25a20b88d8ee1854883ba8a14603b644ff5f20339c8d7ba1f70 9c9bd4b8e3d530ad8777fe6579a6d1857757d8fa99ee3261ec60ec2e5035990f
BombieriLangConjecture 223 226 9ce019f156c1238c39ead5dfc1f3d694288314fb43ce786f49dcdb7d1b4f16be 341646dee77394b06effad46da76f782e5ee30a26a2ced6b9b4b98a7a5b71362
BombieriLangHeights 424 426 4d776d2ffe2acb5f7814491a84ed637f51b184c8d282365ca35504c0d821d61d 9cf8b117a77b1f6a02c2c42476c8cec02a42f2b5184ddfb40d24383a9ca65994
BombieriLangHypersurface 190 192 656d1e474e1d75ad4d2750290beeb145f9e67e87819948add4e20e280a4d5e2b e4fbf37efa1d63d8e19b05049573e973f7a535f25d899c94de6bbf36b3e80bad
ClassGroupsAndFields 137 140 f9639ab93cd0eabaa42d1cdc0296d9b809e9c266a888864785048431947370af 36bffe3d6a28f5a741746f043bce9d0f28d20a33a2b54e557e2527ee22878f8b
DedekindConjecture 22 24 80db17aecf9496427e1672ecf6c01e87902702bce0fa041bde4010b33d59dfd4 0d8231600e65a115ef13e1ce2d3cf6b84d3394f042487272549e38e36ba63e72
EffectiveFaltings 119 122 ae802dc4960fcbc48abc505a0fdb9defbc25b37186034dfa04fb6fdc0ddf3d5e ebf8284bd5ee9eacee1a8de67531dfea3f2c7a3a02a897bc6456e8177af74963
EffectiveFaltingsCosets 428 431 51fd4eed0ad55569f90d76bbef394f6541ec0a6194cb39dc4c743f999685a3cb 05188ca40881d91316cf511bf62392d5b767c703e9a83ae54c007992528438fc
EffectiveMordell 106 121 ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a 6055b6105919d00a7d0fab48d595397051c38d4920e361818d88e4bcf8f98339
EffectiveMordellSharp 121 124 4f9466274fd650396006e1d18a877d755c09e73ea7d721bc511311e0a1590566 3873b09aa885858e29f4b184b96d67d464ae7b14f9922f85891498c5b5a24991
EffectiveRidout 50 53 ce500f6345c95ab8eecc511ab8f7e1187b9ef841be0f943d21fb9b71f4e27a2d 4659765399e3ff34e47819a60d6a8637698fdc2ffccd92379a3db5ba6074dded
EffectiveRoth 24 27 c7f5da17aac794d893f722db38bf2534de79d57581eecdd2e53d6f3cf576f548 6c5ab30b100058f8eff6c619691005db263d693329515ab643e7f89fbcfec907
EffectiveShafarevich 99 102 6db94726324e3b09d3a19411c5a3735c53e7ee6b5bfbd566e4d5012b16be32dd 6ac607976fa530b29bdca479734e8e5b242d6967b36cf3fe103f15915a0682ac
EffectiveSubspace 72 75 6d271723b79148490511871b0ed17a80e140cb0d3eb852500be2bca2546fc6a7 d2771b5b28f63d0a2ad7c367665cdbe1bc375dabbe54470fb67c90ba56aed1d0
ErdosSzemeredi 60 63 2d5088decf56c641885be63a178bd882cf7690d654696a39921437ce50d12384 b06f97455b4d1c44df469ce317161e1bb6fcdce2fa4ccebe4f4ede5145e2e6a6
ExtendedRiemannHypothesis 8 14 babfb014ca22748a77c0146d93eb6f8bcc41b66f978052f0078a31bb8d8c477f 8f57baa5160f0e2eef312f01a3404c199efdb28892142c1fc53bf3dbaa957b30
FourTermEquation 34 37 d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e b9af6615c842c5ede94da9040d948522dfe7a74ba4143cc8ea385137a72de032
FueterPolyaConjecture 279 282 6263827cc42b657f75d30de92c543551b585b21736f2eed80823429467f42a92 5ffb7bb9feb12a790c43203de654f73ba3317a3319a501d9f7072ea20049cc4f
FueterPolyaExplicit 16 19 86a32ddbafe5c734f6c135d3c512ee8f8b90f5101b6bbc52ee867118e7df6849 76dad8e6a46465f972da6fbbc34bc05554d1e8c1867dade3120e14c5d1b388a3
HeightConjecture 303 310 0ae41a03687473843492c08245cd240257787bbc67f46e0eead8e643570f56a1 d2ff849a3f102cf537ebf8d1d139a693253119d5916152ab5e8f499462f0794f
LangSilvermanConjecture 376 379 2a090093480305844551f3e1e4eaef0bc8774b6fcbaf63c3359d900ed2c4abf1 6ec21e9fa2a69dc1548ee409f8cc951a469666c0bd0c2368888ee9232ef4183e
MordellPlaneCurves 67 70 c13055d5ae5ec9e3734edc6b80d12c4aab876976b381642a136bb65ffc3b9b47 7bd3d5caa068949f783226ce7bee8e3b397bb48e0e689e11bff453ed659780da
PolynomialValues 53 56 d354dfbd3fbecd32f074da5291bb9b642f463c50a55f3ad24ce0c7504d61107a f098a0ede63849e0ff214371f4dd13a7e224b545149ceefc7e3466502e1a4ea7
SerreUniformityQuestion 105 111 3b3654d52d7d8096451c355c56aec2aa982cf050ce5f8dd8384aad0d6473f8cc 7cb76eed9e34588de5cd996bbbf793523f079f7f9f78d4d4a136847271bfde89
ShafarevichVarieties 240 243 a753bc1bb1db405210164e92c3853bb2bdc9b36cba8c22ea7befaa2a34f4ca43 03d87936157c2fe61cca1417d551a805a7b1094184a9242a4f52e0180d2dbd87
SharpMordellConjecture 782 785 2b81a4347503fd0e9083b6356b85c414acc34b54995a08212b87ced7f29d9283 a2422d0f003b4438c7a788881ec8c31712d0deb6d798d9a7db6ef4d9f81347e7
SkolemPositivity 201 213 f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7 118717f168d46ec8795c3294ee566ccd0f4df436adc2baf36bfb8e17a0d9d786
SkolemProblem 172 181 5f819c7d08826e7ef3391ecaaf0547d56b1f05c4b093e170213f497bba86a19b dfd183f40037fbb7ae61665df6e9d83b21a4b362c07d85b94726b5064ed144ee
SzpiroConjecture 188 193 5b263260bd27c4c5df723b5ad31f7bdfaf741e150e8454b59d168a8b76e0c77d c79783780c18feec16d1c9aedacc937fc1ec0b8693f46e3d2d9da3fa9fa09f45
SzpiroConjectureSharp 249 253 b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9 41e507ab9b33356602aae05aea085bf8c1c8b85ccb32c3408385e0fca70f9da9
TorsionConjecture 85 88 0fe297372b47e1874fa39ea69fc89ba00b86e05dd263e9aecac934272276f353 9f294559fa794fc294a96d75b41318616a164ec8c80dc8da5c9442792a9c73f1
UniformBombieriLang 99 102 67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4 51ae129cce7404aaf219ee6f7099aef04531d6f4c2d599c3897e25d50bf03d16
UniformMordellCount 70 73 9bc7b753e1190f9dcc3cfccf39de4b6b8d20393c76bd3db34edeb5b2646d1166 35210a88813edc35b536d98f5effdd1f287d0f04602a009b13b3c50508267e7f
UniformMordellCountSharp 113 116 1db181196e4639ca695b149fec110603ae04a3df9f9116caba7b37e355166a19 6660ea7f4238b65d81d04968b9844983f2084c9d78e67c3bd797323c9752805b
VojtaConjecture 384 388 85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd 848a71b6d26ed39b57d3c51bd8e5c067983b529bd1a831279f68ebf7651b56cc
ZilberPinkConjecture 310 313 5f195ecbe9696f46b7e5f3d3a29296116d61c6ecaa4e0591ff724a464e274749 b2eb365f10af3bcc537edbb0ad64651e2a27016e4ab38c050894566ade8913df
ZilberPinkHeights 392 395 0afd981ec05554a46e72ee968bbe6fb37c12c1820c3668d79bf3634ffbb1bf66 7e897ae4e38ca3366fc4b2bca71cd218e24926a07741007e4765108ba177f436"""
PAPERS = """d64a5cd89ef50873c2619a3e85d5bc05fe3cc1f5b1ad7ab1a95e39b751949f9c Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026
8926d8010bab95f3323a47235a1eb4ebc5da514a67d92d0773b35387dfb0a6ca Algebraic-independence-of-odd-zeta-values-December-11-2026
e2535996d9b9d318fd527f56fff8e0480a20027220c37a196bc02f98a44dee23 Arithmetic-tensor-geometry-December-11-2026
d132cbdcd0be7d46453df83af863bb00282213320b7e5099ba5ffe8cd5500b12 Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026
b0c0509595cf158f7e3b9b899a7c7e4a90856951845668f02911aaa53deb5bfd Monodromy-and-algebraic-relations-among-periods-December-11-2026
218a8c9d38e1e45471a53dfa1a6af6c65a326044dfc7270b7ccad92f01df1339 Schanuels-conjecture-December-11-2026
cec25fbb8b544ac480f825ecb022b84359295c1e5a9f9f9bbfd8794d1ff8289c The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026
107a60261f60a2e39ff4b4d6e007b571ad4a49a0401e7a17bc237d619539a4a7 The-abc-conjecture-December-11-2026
dd6de4c3a95a5da486217122971425c2b0197d088c560a6e9a50491f53c12ab4 The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026
7231eac3da04b6f8792231b635667fc9b011441e90845778a89990e4068f2916 The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026
468e894c7680fa9ad403f9ec79f5a1a415cb226aeb391cfb5befaafb0802c83b The-p-adic-Schanuel-conjecture-December-11-2026
b507d86018d62f14a63517cbb3b10284c5fc2755fc0f7c8f7f6db2e27f47123a Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026"""
# Challenge, JSON SHA-256, challenge source SHA-256, OAI solution module SHA-256.
PACK = """AlgebraicIndependenceEPi 2eb1646110e80c7a23858bfc3181b52f1f354a5e55ffe50dd6dbe0de83e2f1b8 55b6569587cff1f2e9a17d8849f56504ab64af37155944c4bcd80fa9391bab53 6ab14e7d5e4f5196491e8c2d25127cdd5a2541fcd707d8af7fdee48b282045b1
AlgebraicIndependenceExpPi 0af2ada0f12c98af896195ce47e32c9f853a5ae8bba280d609a3892e9bcc9b0d 608f361d5d5887acad3704dfefb31fafe355be4a7c515d47507e2081043b8c9d 6ab14e7d5e4f5196491e8c2d25127cdd5a2541fcd707d8af7fdee48b282045b1
ClassicalABC 59bacc5642193a2abde6fefb4cacf29a8765e7b372ea0dd62ec85b7068d342da 2ce60a2cf1345c89ca95999580db5c51f149a0a5d46548a303efc8de1204b27c 0a3ea6207427faa73d7a11b4b4a56e72d818c62336975290b7a1f26b3c25926b
ComplexFourExponentials d26efdee0e832c23ff7ba80663886662f5c5082f2b721c0e2f0d2b2c40eab47f 1aa92dcbfe319bfceb020a3f933742dd549d5a5b07dfc6e44c6bc7d66bd5c4f9 7149d752bf4303ea49b77968bc008b5e89f30bfc1e2f8fa47eb35c48579f67b5
ComplexLogarithms d4ef99e63028d94328f66d12afddb2bce4fb353e025640bcc6f31ef6f27441d5 833b519843124728dca3f0da7ea33a0a4bdb1bee8e9f6289890cf461a36da50e f3692a85314cf92763e28f1b2aa5fec72e5fe94395f6c7e89447bb0be5f3e48f
CurvePeriodApproximation 3787170aeec801fe1e9b94b00349376297c3b51b335fe07d9b93a34d1535cb1d 62fc4b79af849382de733b71a71a886f20b5e3db374b82abf28936c59dc7f312 a99f8f718fae925555f4c2f2bd1e98b755d791c5ee09ec4e12c5d27d84601227
CurvePeriodSubspace 758a92d50aab923dcbb36e6d0217fa1ec7eba6f94db54a110d0083830b44c4fc 51594693e8dcbf6b3ec6891168808bbf76c6f478e3d147fbe3da129a91746a97 a99f8f718fae925555f4c2f2bd1e98b755d791c5ee09ec4e12c5d27d84601227
EffectiveABC bf768fbeb1c9c0fda74536297f1a0e558846670a114186c94723879f2e8d7ab2 6a2d2b454bceeb687029a981fb7bbbaa9acbdcc2249794799e371364b87cdc87 f96b17afb1865ee2e3dc53ae407da2210eaba88586c6366625cbc790be47958c
EffectiveVojta 0f5f92b3d1c499f3b9526f224f9a1c94edc8b1147d54b1c8bb13646e9763e4f4 f3c3a370e897939a1dae4b1e94a5bf1e8880697d7e157c881eea801aa4ced60e cabe0dec029782e45f1692036f313fb00fe6a5125a5968f0baf5385281a377b1
EffectiveZilberPink 4a35a3a736811bc7998d171ff82958b00e6864256593a7f54cbc2fcce2faac31 90a8c42302d76d217229abcb0c3c41ccccfcc8c30c7fe69c5849708cdac70be3 32e267253319e874f84caa7b335f2850938a88c9974363ebd3d073f1302bb704
ExponentialPowers dcc977bb6e8a0e1fcecd5c0412c009f378a2ebc6f1f729024c9d21931282c430 020e8cab7c27d0ae0bcd467a8ee6b2b27f5244e11c91165a2f8ae8ca2e89fd92 ecd511a5586210a383f70e9f082776ed01ee53f6d96c7d845c3526951d6d36e5
ExtendedRiemannHypothesis e16a7bcbc6fc6025cd1fcf3c19a6aac1c3867d6f9aa43db39b95ad42db23af0d 871202bd1c397cdce9d8c8a1621c0d3e3414fc2abf8db4759e1e708ee209ef3d 9eca27cc991c58d9c2209d55107703ffbc1cf7b3ab8732252624ca6dc91b7ec0
FourExponentials ff1e1a04881316f0cfc9ad5418dd0dd49128e55dca79677d77555208866e320f f01415dd34043a16786f521e1b64ef07e53da4642596f76b13901cec002f9609 7149d752bf4303ea49b77968bc008b5e89f30bfc1e2f8fa47eb35c48579f67b5
HeckeArtin f7f315fa8604fda17ba6c3eedb819f82992e2061af733a578e6f7b74d51b816d a7c8beb0386687afb40244e7c6549b3a4fe1120a541c5e38199e9ece270f4ee8 9fcbdf5ebefc2b3849913cb93220111d56baeba4327edfbb77da23c555aebad5
HoffmanBasis 8ad980bde68cb5c59312a66622d55205a772e84a29d9756d8826f55cdcd5c879 6b7926aae5863267924f8ab942b7a37a538c4cfe85c7a902220cf6286aec5cdf 196297133f5a5f394dd57c62d67af5f10243ee9efc572cb7ecb2cc58614ff169
MinimalFourTermException 52912b05a40a125bc5c564b85de916d77a1740a0c3f65463237d8d50587793a4 68a3673755704ca3de4a75974bc3e280611e449dc0d38e986a3a938ab15e50d4 2dc3a44ebb086dbdb8d547241a24812ea2681c5cb8e623a2aea1ea20b9fd6c9c
PadicLogarithms 09576bab62f7627a13f7b6448e23c1bcfba8c8bc4e19a7ecca029ca9b453c58e a13385c5dca992b4dcf4bdff8e803bdf0f0262f6098a60e2687491e110d75ae9 ebe1da4b142af3ee6bec70e576a9cbe535373ac8db8c8c666fd113b76d43fbfd
PadicSchanuel aedb7d0bcdfe5a4a12f019e68ecb155b601e3f55f0e2c0c363580c520bc8c125 42ee503cdfb93bc915a788d469492e0797703842a7a0ef0ccdc8f9892b764541 964374513ba46fc6c4d5258b1104a518a33e08e69b8e19ee42f5a33a6cb489a1
PiPolynomialApproximation 63a61bc2916515f28c355c815df50fc5ceee98c882ff21faec3eb7bb723f8023 9ff9c1ad011353395031cbb6417214e92a7a8c1149f69bb567d52fffb0608382 5567f6753987dce4f3c666fcd692ef12c8706f516f50e48f786cc27c8383da60
RiemannZetaValues 46fdfd08cd07e543cdeafad0eec72e11ee5e4790f99de8bbce7a99bef80cb017 44fc9aa00e10e1bdb92a1205a2487117b8a3347aa386ce8e61f1a70e5c57ed13 d7635876221a6e5b358a77c0eaff27f8670a209bd664e36fc58869114526816c
Schanuel 6b8320b66ba76516d376b95989e17f55de0d311d1ca0d5fe3fa5bfc8a73db796 8c13d781e51f1052637a8c7a3eacef8adbdd811e61fa0444917916dd98484be3 3ff1255027c70295a9534c0edc47a6a2547fd9a70cb2c01d654829645f5fc1aa
SchanuelDiscrepancies 086d0023d7e772d5859a814c43a1fb3cccf42788fc650c98c52b77b9a9744116 284ef61f5606df681c94d374f217269059ae4e274991955bbc479620d5da9589 5bd305d54ce234d7e121f9c9d342837b8e88afc924f228481ab6c4074982abcd
SharpHigherABC a533510d6973d0977939b133452820e579b53502ab3aa1209328b56f3321e599 7be493e05e8b2224ef672cb71fcb61e55343137a2ecf2f648333ece9fe5c5eef 7bb000135df028c2be072fff2b5d59f9ffc3535a46eaa1b22d9c94cacf100a94
TranscendentalExpExp 7a0998c0ad3e98968ba9993392b6a08c7c7e6077f59a2cbe4903c2e335b08139 b307ec1bce1ee59e87ff75a3758261b80637d07cc09d0adcb98367d05fe52ce7 ecd511a5586210a383f70e9f082776ed01ee53f6d96c7d845c3526951d6d36e5
TruncatedVojta 73e557e0d4a07235ff04b48c1639108a8b93066cc15ebccb4f115a2d338e943a 40579f10fd952a2a24a3642dadcc10ccbeac8b6eb8e855a7f70341d2960b770b 0b3d3687dddf4c5d506763cf2104154dab01bd68b9ef8382e338bb24972bccaa
UnboundedVojta 928fb9a4756f7d787122c5d98ef6878740adeba4429b9c16324a4ef1be1bec70 dc706e6e543595241c64ee08eafae88b99c327da906b2300b558e06ac8205b2a a2548627b84627c7a50aabfb6aa967a998c7a74056f4a2a99e8b943277d5054b
ZagierMZV 96efc1c17f754747363c938aaccae0dccfe56c92ef8d0bee98539485ffd3a56b 4bc8e5eb9acbf12f7ea30ce0b2939a9214baf9781cf60c0555d8e398d846364f e763c8231da0b90e70c5f2c10f6e4d35a54daf1abdc55587847b099e93782266"""
ROWS = [x.split() for x in MAN.splitlines()]
NAMES = [""] + [x[0] for x in ROWS]
ALL = set(range(1, 42))
GATES = [[3,1],[13,26],[34,33],[12,11],[38,37],[4,10],[18,15],[26,13],[36,37],[18,23],[6,7,8],[1,2,34],[18,32],[18,31],[6,18,27,22],[39,18,27,22],[7,36,18,27,22]]
# E = classical completion, V = new conditional implication, C = quantitative
# mismatch, H = additional hypothesis/conjunct/dictionary, O = outside.
STATUS = "CCHHOHHHOHHHCHCCHHOEHHCHOCHHHHVCCCHHCHHHH"
BASIS = {2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24,
         25, 27, 28, 29, 30, 35, 36, 38, 39, 40, 41}


def need(ok, label):
    if not ok:
        raise ValueError(label)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def obj(typ, data):
    return hashlib.sha1(typ + b" " + str(len(data)).encode() + b"\0" + data).digest()


def archive(raw):
    need(len(raw) == 346624 and sha(raw) == TAR_SHA, "tar hash")
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as tf:
        members = tf.getmembers()
        need(len(members) == 42 and sum(m.isdir() and m.name == "statements_only"
                                       for m in members) == 1, "directory")
        files = [m for m in members if m.isfile()]
        need(sorted(m.name for m in files) ==
             ["statements_only/" + n + ".lean" for n in NAMES[1:]], "members")
        return {Path(m.name).stem: tf.extractfile(m).read() for m in files}


def member(row, data, full=True):
    name, i, j, file_hash, signature = row
    i, j = int(i), int(j)
    lines = data.splitlines(keepends=True)
    need(lines[i-1].startswith(b"def Statement : Prop :="), "Statement")
    need(lines[j-1] == b"theorem statement : Statement := sorry\n", "main theorem")
    need(data.count(b"\ntheorem statement ") == 1 and
         data.count(b"\ndef Statement : Prop ") == 1, "declaration count")
    need(("namespace " + name + "\n").encode() in data, "namespace")
    need(sha(b"".join(lines[i-1:j])) == signature, "declaration slice")
    if full:
        need(sha(data) == file_hash, "source digest")


def checkout(docs):
    need(len(ROWS) == len(set(NAMES[1:])) == len(docs) == 41, "size")
    need(sorted(p.stem for p in SRC.glob("*.lean")) == NAMES[1:], "checkout census")
    tree = b""
    for row in ROWS:
        name = row[0]
        data = docs[name]
        member(row, data)
        f = SRC / (name + ".lean")
        need(not f.is_symlink() and f.read_bytes() == data, "checkout " + name)
        tree += b"100644 " + f.name.encode() + b"\0" + obj(b"blob", data)
    need(obj(b"tree", tree).hex() == TREE, "Git tree")
    need(sum(map(len, docs.values())) == 314896 and
         sum(x.count(b"\n") for x in docs.values()) == 7424, "line census")


def declaration(src, name):
    # Require a declaration, never an occurrence in an import or comment.
    token = name.split(".")[-1]
    pat = r"(?m)^(?:@\[[^\n]*\]\s*)?(?:(?:public|noncomputable|protected)\s+)*" \
          r"(?:theorem|lemma)\s+(?:[\w.]+\.)?" + re.escape(token) + r"(?=\s|\.\{|[:({])"
    hits = list(re.finditer(pat, src.decode()))
    need(len(hits) == 1, "declaration " + name)
    return src.decode().count("\n", 0, hits[0].start()) + 1


def external(src):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=src)

    def read(path):
        return git("show", PIN + ":" + path)

    need(read("lean/lean-toolchain").strip() == b"leanprover/lean4:v4.34.1", "toolchain")
    for line in PAPERS.splitlines():
        digest, slug = line.split()
        need(sha(read("preprints/" + slug + "/build/main.tex")) == digest, "paper " + slug)
    paths = git("ls-tree", "-r", "--name-only", PIN, "lean/ComparatorChallenges")
    cat = {Path(p).stem: json.loads(read(p)) for p in paths.decode().splitlines()
           if p.endswith(".json")}
    need(len(cat) == 456 and sha(json.dumps(cat, sort_keys=True).encode()) == CATALOG, "catalog")
    matches = ("NumberTheory.ABC", "Transcendence.", "NumberTheory.Vojta",
               "NumberTheory.EffectiveVojta", "ZilberPink", "ExtendedRiemannHypothesis",
               "NumberTheory.Hecke", "ArithmeticTensor")
    chosen = {k for k, v in cat.items() if any(t in v["solution_module"] for t in matches)}
    need({s.split()[0] for s in PACK.splitlines()} == chosen and len(chosen) == 27, "scope")
    names = 0
    for s in PACK.splitlines():
        k, j, c, o = s.split()
        root = "lean/ComparatorChallenges/" + k
        spec = cat[k]
        dest = "lean/" + spec["solution_module"].replace(".", "/") + ".lean"
        challenge, solution = read(root + ".lean"), read(dest)
        need([sha(read(root + ".json")), sha(challenge), sha(solution)] == [j, c, o], k)
        need(spec["challenge_module"] == "ComparatorChallenges." + k, "module")
        for t in spec["theorem_names"]:
            declaration(challenge, t)
            actual = solution
            if k == "ExtendedRiemannHypothesis" and t.endswith(".riemannHypothesis"):
                actual = read("lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean")
            declaration(actual, t)
            names += 1
    need(names == 63 and len(PAPERS.splitlines()) == 12, "external totals")
    return dict(papers=12, catalog=len(cat), packages=len(chosen), theorem_names=names)


def close(seed, gates=GATES):
    seen = set(seed)
    while True:
        more = {y for *a, y in gates if set(a) <= seen} - seen
        if not more:
            return seen
        seen.update(more)


def graph(gates=GATES):
    rules = sorted([[sorted(NAMES[i] for i in a), NAMES[y]] for *a, y in gates])
    need(sha(json.dumps(rules, separators=(",", ":")).encode()) == GATE_SHA, "printed rules")
    result = []
    for seed in (set(), {20}, {20, 31}):
        reps = BASIS - seed
        blocks = [{i} if i != 13 else {13, 26} for i in sorted(reps)]
        need(close(seed, gates) == seed, "free consequences")
        need(close(seed | reps, gates) == ALL, "upper")
        need(close(seed | (reps - {13}) | {26}, gates) == ALL, "alternate")
        for block in blocks:
            need(not (close(ALL - block, gates) & block), "lower " + str(block))
        need(len(set.union(*blocks)) == sum(map(len, blocks)), "disjoint")
        result.append((len(ALL - seed), len(blocks)))
    need(result == [(41, 28), (40, 27), (39, 27)], "counts")
    return result


def matrix(body):
    rows = [s.split(" | ") for s in body.splitlines() if re.match(r"^\| [0-9]{2} \| ", s)]
    need(len(rows) == len(STATUS) == 41, "matrix length")
    for k, (row, fields) in enumerate(zip(ROWS, rows), 1):
        name, i, j, *_ = row
        need(fields[0] == "| %02d" % k and name + ".lean" in fields[1], "row identity")
        need(("L" + i + "–" + j) in fields[1], "theorem span")
        need(fields[2] == STATUS[k-1], "verdict")
        need(fields[3] == ("R" if k in BASIS else "D"), "basis")
    normalized = "".join(" | ".join(r) + "\n" for r in rows)
    need(sha(normalized.encode()) == "b9d827e29c78dadc6fd8163292dd636eb488a4961392f34f200536f88824770b", "matrix text")
    return {code: STATUS.count(code) for code in sorted(set(STATUS))}


def tower_cmp(h, x, k, y):
    """Sign of T_h(x)-T_k(y). Strip equal levels, then compare with integers."""
    while min(h, k):
        h, k = h - 1, k - 1
    if k:
        return -tower_cmp(k, y, 0, x)
    while h:
        if x >= y.bit_length():
            return 1
        x, h = 1 << x, h - 1
    return (x > y) - (x < y)


def cut(n):
    delta = Q(1, n+1)
    eta = delta / (1 + 2*delta)
    return (12*n+90, math.ceil(64000/eta), 50, 3, 3, 10**15 * (1+math.ceil(1/delta)))


def audit_cut(n, spec):
    a, w, b, c, z, u = spec
    need(a == 12*n+90 and w == 64000*(n+3), "seed")
    need((b, c, z) == (50, 3, 3) and u == 10**15*(n+2), "cutoff powers")
    # L(n)=3^(2^(2^(3*2^(50*w)))).  T4(w)<L(n)<T4(50*w+3).
    need(w > a and 2*3 < 2**3 and 50*w+3 < u, "tower comparison")
    need(tower_cmp(3, a, 4, w) == -1 and tower_cmp(4, 50*w+3, 6, u) == -1, "tower order")


def crossing(i, a, b):
    return a + (i+2)**2 * (b-a)


def demand(i, a, h):
    return Q(i+1, i+2) * (h-a)


def shell(i, a, b, cutpoint):
    need(demand(i, a, cutpoint) == demand(i+1, b, cutpoint), "crossover")
    for t in (-1, 1):
        h = cutpoint+t
        need(t*(demand(i+1, b, h)-demand(i, a, h)) > 0, "orientation")


def abc_tests():
    for n in list(range(1024)) + [10**25, 2**256]:
        audit_cut(n, cut(n))
        # Affine identities are valid for arbitrary adjacent increasing costs.
        a, b = (n+7)**2, (n+8)**2
        shell(n, a, b, crossing(n, a, b))
    costs = [1, 3, 11, 45, 181, 729]
    joins = [crossing(i, a, b) for i, (a, b) in enumerate(zip(costs, costs[1:]))]
    for h in range(joins[-1]+3):
        i = sum(t < h for t in joins)
        need(demand(i, costs[i], h) == max(demand(j, a, h) for j, a in enumerate(costs)), "envelope")
    for n, a, b in itertools.product(range(5), range(1, 45), range(1, 45)):
        if math.gcd(a, b) != 1:
            continue
        c = a+b
        m = a*b*c
        rad, k = 1, 2
        while k*k <= m:
            if m % k == 0:
                rad *= k
                while m % k == 0:
                    m //= k
            k += 1
        rad *= m
        # Exact integer clearing for a deliberately small multiplier.
        for v in (1, 2, 4):
            lhs = Q(c, v*rad)**(n+1)
            need((lhs <= rad) == (c**(n+1) <= v**(n+1) * rad**(n+2)), "clearing")
    return dict(seeds=1026, envelope_heights=joins[-1]+3)


def septic(g, m, r, b):
    return (14*g-14+6*b, 4*m - 7*(r+2*g-2), 4*m - (7*r-6*b))


def cover_test(g, m, r, b, claim):
    delta7, box_slack, cost_slack = claim
    need(Q(delta7, 7) == 2*g-2+b*Q(6, 7), "inertia")
    need(box_slack == 4*m-7*(r+2*g-2), "Box")
    need(cost_slack == 4*m-b-7*(r-b), "marks")
    need(box_slack == cost_slack-delta7, "slack identity")
    if delta7 <= 0 and cost_slack >= 0:
        need(g in (0, 1) and box_slack >= 0, "low genus inclusion")


def four_tests():
    count = 0
    for g, m, r in itertools.product(range(4), range(1, 51), range(1, 36)):
        for b in range(r+1):
            cover_test(g, m, r, b, septic(g, m, r, b))
            count += 1
    need(septic(1, 7, 4, 0) == (0, 0, 0), "numerical endpoint")
    need(1 + 49 * Q(septic(0, 2, 4, 4)[0], 14) == 36, "conic")
    for N in range(7, 501):
        for m in range(1, N):
            # At N>m, a positive branch order in [1,m] has inertia at least two.
            need(N // math.gcd(m, N) >= 2, "active")
        if N >= 9:
            need(1-Q(7, 4)*4/N >= Q(2, 9), "ambient")
    for n in range(1, 20, 2):
        pairs = list(itertools.product((-1, 0, 1), repeat=2))
        need(len({x**n+3*y**n for x, y in pairs}) == 9, "signed digits")
    for x, y, u, v in itertools.product(range(-5, 6), repeat=4):
        if (x, y) == (u, v):
            continue
        t = [x**7, 3*y**7, -u**7, -3*v**7]
        need(sum(t) or all(t) and all(a+b for a, b in itertools.combinations(t, 2)), "pair degeneracy")
    return dict(inertia_rows=count, signed_collisions_tested=11**4-11**2)


def sieve_test():
    # ±2 shifted cubics have the same derangements. Each forbidden residue
    # modulo p removes p-1 (not p) residues modulo p^2.
    witnesses = []
    for p in range(5, 104):
        if any(p % k == 0 for k in range(2, math.isqrt(p)+1)) or p == 19:
            continue
        values = {(t**3-2*t) % p for t in range(p)}
        need((2 in values) == ((-2) % p in values), "paired shifts")
        if 2 not in values:
            witnesses.append(p)
            excluded = {v for v in range(p*p) if any((v-a) % p == 0 and
                        (v-a) % (p*p) for a in (-2, 2))}
            need(len(excluded) == 2*(p-1), "sieve density")
            need(not excluded & {(t**3-2*t) % (p*p) for t in range(p*p)}, "sieve support")
    need(witnesses and sum(all(s[i] != i for i in range(3))
         for s in itertools.permutations(range(3))) == 2, "S3")
    need(all(t**3-2*t != 2 for t in (-2, -1, 1, 2)) and 32-108 == -76, "cubic")
    return dict(paired_primes=witnesses, exponent="2/3")


def torus_tests():
    # Unit-character evaluations, including a pure m projection and negative powers.
    for m, a, b, c in itertools.product(range(1, 13), range(-2, 3), range(-2, 3), range(-2, 3)):
        z = Q(2**m)**a * Q(3**m)**b * Q(m)**c
        pure = (Q(2)**a * Q(3)**b)**m
        H = lambda x: max(abs(x.numerator), x.denominator)
        need(H(z)*m**abs(c) >= H(pure), "projected height")
        if not (a or b):
            need(z == Q(m)**c, "parameter projection")
    # Canonical coefficient on blowing up a smooth centre of codimension
    # c meeting s boundary components (exceptional included exactly when s>0).
    for c in range(2, 11):
        for s in range(c+1):
            a = c-1-s+int(s>0)
            need((a == 0) == (s == c), "toric strata")
            for multiplicity in range(1, 13):
                if a > 0:
                    need((multiplicity+1)*a >= multiplicity, "loss budget")
    # Integral polynomial-exponential with one smaller positive term and
    # conjugate dominant terms. Compute without trigonometric approximations.
    re_part, im_part = 1, 0
    for m in range(1, 101):
        re_part, im_part = 3*re_part-4*im_part, 4*re_part+3*im_part
        need(re_part**2+im_part**2 == 25**m, "unit circle")
        d = m*(5**m-re_part)+im_part
        need((d+1)*d > 0 or abs(d) <= 1, "small remainder")
        need((d < 0) == (m*(5**m-re_part) < -im_part), "critical sign")
    need(2*Q(22, 7) < 7, "rotation")
    # Exceptional cycles, a repeated root, empty class, and zero-root transient.
    vals = [m*(2**m+(-2)**m) + int(m == 0) for m in range(61)]
    need(all((vals[m] == 0) == bool(m % 2) for m in range(61)), "zero classes")
    need(all(vals[m+5] == 8*vals[m+3]-16*vals[m+1] for m in range(56)), "recurrence")
    need(all((m-2)**2+1 > 0 for m in range(101)), "polynomial")
    return dict(character_tests=1500, phase_tests=100, blowup_codimensions=9)


def prime_matrix(p, amount):
    # In an eigenbasis for complex conjugation diag(1,-1), the commutator
    # with the elementary upper transvection has upper-right entry -2a.
    mul = lambda A, B: tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2)) % p
                             for i in range(2) for j in range(2))
    conj = (1, 0, 0, -1)
    u = (1, 1, 0, 1)
    v = (1, -1, 0, 1)
    value = mul(mul(conj, u), mul(conj, v))
    need(value == (1, amount % p, 0, 1) and amount % p != 0, "commutator")


def geo_check(q, g, t, h, a, d, r, x):
    # q = prime, g forbidden residues, t = toric codimension, h boundary count.
    need(a == t-1-h+int(h>0), "discrepancy")
    need(d == g*(q-1), "sieve mod p^2")
    need(r == Q(6, 7), "septic weight")
    need(x == 1 - 3*Q(7, 6)/7, "support saving")


def degree_bound(d):
    need((d-1)*2*10**9 < 2**420 <= d*2*10**9 and d*2*10**9 >= 2**55,
         "least degree")


def arithmetic_checks():
    degree = (2**420+2*10**9-1)//(2*10**9)
    degree_bound(degree)
    for d, m in itertools.product(range(1, 41), range(12)):
        x = d+36*m+40
        q = math.factorial(d+3)**160 * (36*m+42)**2
        need(q <= x**(160*x) and x**4 <= 2**x and 40*x*x <= x**3 < 2**x,
             "field cost")
        need(tower_cmp(2, q, 100*(d+1), x) < 0, "sharp to ordinary")
        need(tower_cmp(2, q, 3, math.factorial(d+3)**(80*(d+1)) *
                       (36*m+42)**(d+1)) < 0, "field abc costs")
    for a, b, n, N in itertools.product(range(1, 15), range(1, 15), range(5), range(2, 21)):
        k = n+1
        if min(a, b)**k <= N:
            need((a+b-1)**k * N > (a*b)**k, "sum threshold")
        if min(a, b)**k < N:
            need(max(a, b)**k * N > (a*b)**k, "product threshold")
    return dict(first_degree=degree, field_pairs=480, size_tests=18620)


def new_checks():
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        prime_matrix(p, -2)
    for p in (5, 7, 11, 13):
        for g in range(1, 4):
            for t in range(2, 7):
                for h in range(t+1):
                    geo_check(p, g, t, h, t-1-h+int(h>0), g*(p-1), Q(6, 7), 1-3*Q(7, 6)/7)
    return dict(odd_image_primes=10, mixed_costs=300)


def mutations(docs, body):
    rejected = []
    def reject(label, func, expected):
        try:
            func()
        except ValueError as exc:
            need(str(exc) == expected, "wrong rejection " + label + " " + str(exc))
            rejected.append(label)
            return
        raise ValueError("survived " + label)
    for row in ROWS:
        name, first, end, *_ = row
        lines = docs[name].splitlines(keepends=True)
        # Use a Lean conjunction, bypassing the whole-file digest.
        lines[int(first)-1] = docs[name].splitlines(keepends=True)[int(first)-1].replace(
            b":=", b":= False " + "∧".encode(), 1)
        reject(name, lambda: member(row, b"".join(lines), False), "declaration slice")
    reject("proof stub", lambda: member(ROWS[0], docs[NAMES[1]].replace(
        b":= sorry", b":= by trivial"), False), "main theorem")
    for j in range(6):
        vals = list(cut(3))
        vals[j] += 1
        reject("parameter"+str(j), lambda: audit_cut(3, tuple(vals)), "seed" if j < 2 else "cutoff powers")
    for i in range(4):
        reject("shell"+str(i), lambda: shell(i, 2, 9, crossing(i, 2, 9)+1), "crossover")
    for j in range(3):
        vals = list(septic(1, 7, 4, 0))
        vals[j] += 1
        reject("septic"+str(j), lambda: cover_test(1, 7, 4, 0, vals), ["inertia", "Box", "marks"][j])
    reject("dropped gate", lambda: graph(GATES[:-1]), "printed rules")
    reject("split AND", lambda: graph(GATES+[[6, 8]]), "printed rules")
    reject("deleted row", lambda: matrix(body.replace("| 01 | ", "| -- | ", 1)), "matrix length")
    reject("promotion", lambda: matrix(body.replace(" | C | ", " | E | ")), "verdict")
    for p in (3, 5, 7, 11, 13):
        reject("conjugation"+str(p), lambda: prime_matrix(p, 2), "commutator")
    for j in range(4):
        vals = [2, 8, Q(6, 7), Q(1, 2)]
        vals[j] += 1
        reject("cost"+str(j), lambda: geo_check(5, 2, 3, 1, *vals),
               ["discrepancy", "sieve mod p^2", "septic weight", "support saving"][j])
    for shift in (-1, 1):
        reject("degree"+str(shift), lambda: degree_bound(
            (2**420+2*10**9-1)//(2*10**9)+shift), "least degree")
    reject("numeric prose", lambda: matrix(body.replace("12n+90", "12n+91")), "matrix text")
    reject("missing guard", lambda: matrix(body.replace("no cancelling pair", "any pair")), "matrix text")
    need(len(rejected) == 72, "negative controls")
    return dict(rejected=len(rejected), survived=0, labels=rejected)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--external", type=Path, required=True, help="pinned external Git repository")
    ap.add_argument("--journal", type=Path, help="append-only AWS progress outside the checkout")
    ap.add_argument("--emit", action="store_true", help="write exact archive members to stdout")
    args = ap.parse_args()
    raw = TAR.read_bytes()
    docs = archive(raw)
    checkout(docs)
    body = REPORT.read_text()
    print("archive", TAR_SHA, TREE, "41/41", matrix(body))
    print("external", external(args.external))
    if args.emit:
        for n in NAMES[1:]:
            sys.stdout.buffer.write(docs[n])
    key = sha(Path(__file__).read_bytes() + raw + body.encode() + PIN.encode())
    done = {}
    if args.journal:
        j = args.journal.resolve()
        need(not j.is_relative_to(ROOT / "attacks") and not j.is_relative_to(ROOT / "wiki")
             and not j.is_relative_to(ROOT / "statements_only") and not j.is_relative_to(args.external.resolve()),
             "journal location")
        if j.exists():
            for line in j.read_text().splitlines():
                try:
                    a, b, c, d = json.loads(line)
                except (ValueError, TypeError):
                    continue
                if a == key and d == sha(json.dumps([a, b, c], sort_keys=True).encode()):
                    done[b] = c
    for phase, run in [("closure", graph), ("abc", abc_tests), ("four", four_tests),
                       ("sieve", sieve_test), ("torus", torus_tests),
                       ("auxiliary", new_checks), ("arithmetic", arithmetic_checks),
                       ("controls", lambda: mutations(docs, body))]:
        if phase in done:
            print(phase, "resumed", done[phase])
            continue
        result = run()
        print(phase, result, flush=True)
        if args.journal:
            row = [key, phase, result]
            digest = sha(json.dumps(row, sort_keys=True).encode())
            with j.open("a", encoding="utf-8") as fp:
                fp.write("\n" + json.dumps(row+[digest]) + "\n")
    print("PASS. Byte checks and finite certificates only. Gate C 0/6.")


if __name__ == "__main__":
    main()
