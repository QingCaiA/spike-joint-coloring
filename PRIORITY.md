# 查新报告与主张边界

核查日为 2026 年 12 月 13 日，按北京时间记录。范围包括原始提问、直接前作、相邻学科的等价写法、论文引文和公开证明库。已在证明编译后按定理重新检索。本文区分数学结果、论证方法和 Lean 形式化三种优先权，三者均未确认全球首次。

## 原问题何时、以何种量词出现

- [Benmedjdoub 的博士论文，第 3 章](https://www.labri.fr/perso/sopena/pmwiki/uploads/PhDStudents/PhD_thesis_Benmedjdoub.pdf#page=42)及[书目第 12 项](https://www.labri.fr/perso/sopena/pmwiki/uploads/PhDStudents/PhD_thesis_Benmedjdoub.pdf#page=145)给出 DIMACOS 2015 相关报告的线索，未确定当时是否已明确提出本问。
- [HAL 记录](https://hal.science/hal-01279943)的[索引镜像](https://www.academia.edu/91395006/2_DISTANCE_Colorings_of_Integer_Distance_Graphs)标出 2016-02-28 提交。未独立确定 HAL 文件首次对外开放时刻。[arXiv 版本记录](https://arxiv.org/abs/1602.09111)明确给出 2016-02-29 19:32:14 UTC 的 v1 提交时间。最早能直接核对明确公开问题文字的是该版本的[第 6 节，第 12 页](https://arxiv.org/pdf/1602.09111#page=12)。提交时间不能精确代替首次传播时间。
- Benmedjdoub、Sopena、Bouchemakh 询问的是完整确定两族整数距离图的二距离色数。这里研究第二族，任意整数 $2\le m<a$，顶点为所有整数，边差为 $1,\ldots,m,a$，相距一步或两步的不同点异色。原题没有额外周期要求，没有指定 $(6,154)$，也没有提出这里用作比较的候选公式。[预印本第 5 节](https://arxiv.org/pdf/1602.09111#page=10)的定理 10、11 和推论 12 处理最小值与上下界。另参见[2016 年公报](https://liforce.usthb.dz/wp-content/uploads/2023/07/article072016.pdf)和[2019 年期刊版](https://doi.org/10.7151/dmgt.2040)。同一组作者的这些版本不计为多个独立解答。

## 直接前作

2026-12-12 的同账号工作按提交逐个核对。仓库创建日、提交时间和首次公开可读时刻可能不同。

1. [interval-spike-squares，21b14ea](https://github.com/QingCaiA/interval-spike-squares/tree/21b14ea1ce39cfebfb960d97af740a47cae97c4a)给出图定义、窗口论证、最小色数判据、周期 $n$ 的精确条件及部分分类。这里沿用图定义和周期构造。
2. [spike-classification，6bd7ea6](https://github.com/QingCaiA/spike-classification/tree/6bd7ea65b25b8c7ed2b20b70ba8e4fb7d55ae1ba)已经给出其他余数、最后分支部分区间、任意输入的有限判定、两侧切点、旧下界 $(4n-L)b\le4qk$ 和高密度矩形。此前固定商的反例可以有任意大误差。本次没有重新主张反例存在性或通用可判定性。
3. [spike-last-residue，e0b2818](https://github.com/QingCaiA/spike-last-residue/tree/e0b28186f69776b5c22899ec90dd93407912b87f)已证明 $16q+8<3L$ 且 $L+3\le6q$ 时 $\chi=K+5$，另有矩形平移、完整等差段重组和有理旋转的限制。这些限制只针对特定构造。本次直接复用错位列定理，新增部分是严格下界和它带来的扩展区间。沿用的 26 个模块见[文件指纹](verification/baseline.txt)和[许可说明](NOTICE.md)。

## 逐项比较

### 严格下界、边界族和普通精确色数

最接近的直接方法是前作的 [Row.pack](https://github.com/QingCaiA/spike-classification/blob/6bd7ea65b25b8c7ed2b20b70ba8e4fb7d55ae1ba/Solution/Packing.lean) 与 [Border](https://github.com/QingCaiA/spike-classification/blob/6bd7ea65b25b8c7ed2b20b70ba8e4fb7d55ae1ba/Solution/Border.lean)。本次新增的是紧缺跨度对小盈余的排他使用、两种修正支付、连续 $7q+1$ 个起点内的正代价以及实际多重着色上的定量下界。等号排除使 [edge_family](Joint.lean) 的整个边界族得以确定。$(6,139)$ 是其中一项。此前下界在这条线上允许少用一色，已在同一定理中核对。

[Carraher 等，2014-01-28](https://arxiv.org/abs/1401.7183)已经给出独立密度周期性和[局部分摊框架](https://arxiv.org/pdf/1401.7183#page=1)。这些思想有先例。[Liu 与 Zhu，2008 年 10 月](https://doi.org/10.1016/j.ejc.2007.09.007)研究两个区间的分数染色。去掉 $2a$ 后与本题密切相关，恢复该禁差会改变允许的构造和局部盈余。本次只按可得题录、摘要和索引内容比较该文，全文链接并非始终可读取。

[Natalchenko 与 Sagdeev，2024-07-01 提交、2025-06-06 修订](https://arxiv.org/abs/2407.01101)研究相同间隙成两段排列的平移打包。另查[非混合间隙的后续解答](https://itsdavis.com/solved-conjectures/results/nonmixed-gap-packing/)和[对称四点集的后续解答](https://itsdavis.com/solved-conjectures/results/symmetric-four-point-density/)，二者在核查时均提供了 Lean 验证范围。这里闭邻域按位置排列，在两端各有一个长间隙，中间是一串单位间隙。不能直接套用上述两类结论。没有重跑这些外部证明。

在给出精确普通色数的各项中，**cycle_band** 的构造来自第一项前作，**five_band** 和 **seven_band** 的构造来自第三项。**seven_family** 核对的是每个 $q\ge6$ 上一族精确值及其与旧候选式的比较。未找到外部文献或更强通式覆盖这些完整范围。单个小点可能曾经通过其他计算得到。

### 联合匹配、循环间距及定量缺陷

[Ekstein、Holub、Lidický，2011-05-27](https://arxiv.org/pdf/1105.5652#page=6)已在填充染色中联合限制多种颜色的占位。[Zhang，2026-09-08 提交、2026-12-02 修订](https://arxiv.org/abs/2609.09018)以[引理 2 的整数势函数](https://arxiv.org/pdf/2609.09018#page=3)控制多个低编号颜色。两项工作使用依标签而异的距离约束。这里的每个标签服从同一个禁差集。

本次先在整个临界范围证明了四项移窗条件必有一项失败。对末端另用一种证明，只检查两个距离。在每个方向分别提出匹配要求，即可给出失败间距的统一多项式上界。与前作平移矩形漏点和 304 段重排的差别是，这里以任意整线着色为前提，局部匹配可能随点变化，且结论是必有缺陷。**linked_witness** 为已知高密度单色矩形补充了逐点双向匹配性质。与最接近的工作相比，未查到相同的循环占位冲突、端点局部结论或更强的无条件色数解答。没有依据宣称压缩循环、整数势函数、抽屉原理或周期延拓本身首次使用。

### 指定 $2a+1$ 周期的分类

原论文[第 5 节定理 11 的第 3 种情形](https://arxiv.org/pdf/1602.09111#page=11)已经使用该周期。前作也已精确处理周期 $n$。本次的 **square_double_iff** 在 $qK-1\le n\le qK+L-2$ 给出周期 $2a+1$ 对所有调色板大小的充要条件，涉及倍坐标中奇偶间距造成的容量损失。原文使用过这个周期，模乘分箱也是既有技术。该充要条件作为循环图参数，存在被不同记号的定理涵盖的可能。检索了 circulant graphs、powers of cycles、consecutive jumps、odd and even jumps、additional chords 等写法，并比对 [Heuberger 的循环图研究](https://www.opt.math.tugraz.at/~cheub/publications/circulant.pdf)，未定位到恰好给出这里完整判据的定理。

### 引文、代码与检索边界

- [Holub 与 Hofman，2023](https://dspace.zcu.cz/items/9bf372a9-ab55-4878-8fe0-32dddaddcd71)涉及 $D(1,t)$ 和 $D(1,2,t)$，后者只及 $m=2$。按摘要核对，受限全文未作穷尽排查。[Brešar 等，2024-05-29](https://arxiv.org/abs/2405.18904)只涉及两元素距离集。另有[恰好距离二的着色](https://link.springer.com/chapter/10.1007/978-981-19-0471-4_8)和[总染色](https://arxiv.org/abs/2609.10107)等不同约束。
- 引文索引交叉检查了 [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.7151/dmgt.2040?fields=title,citations.title,citations.year,citations.externalIds) 的 6 条记录及 [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.7151/dmgt.2040) 的 5 条记录，二者有重合。[OpenAlex](https://api.openalex.org/works/https://doi.org/10.7151/dmgt.2040) 显示的引用量为 8，列表查询遇到 HTTP 429，未逐条核完。筛查以题录、摘要及可访问的相关全文为主。
- 检索过 ordinary square coloring、2-distance colouring、L(1,1)-labeling、S-packing、missing differences、nonmixed gaps、joint density、circulant jumps、整数距离图平方染色、法语 coloration de graphes de distance 等。还将 6、139、154、161、309、532、8504、6880224 及上下界系数组合检索，查看 arXiv、期刊与作者页、公开证明目录、MathOverflow 和 GitHub。
- 发布前 GitHub 公开 Lean 仓库检索中，含 “distance graphs” 的查询返回 14 个仓库。对公开 Lean 代码分别检索 1602.09111、spike-last-residue、square_double_iff、ideal_band_period、defect_6_154 以及同时包含 8504、309、456 的文件，均未返回匹配。已知前作也可能漏检，因此零结果的证据强度有限。
- 没有覆盖所有付费数据库、未索引论文、私人代码、同日新稿及学位论文。Lean 检查声明与证明是否一致，无法代替同行评审或优先权判断。这里不宣称整个 2016 年母题已解。
