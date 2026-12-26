# Gvozdjak 猜想与等长蜘蛛树的 Lean 4 证明

署名：Nai Yuming。项目包含路径双端点充要判据、Gvozdjak 博士论文一基等价表述、等长蜘蛛树任意顶点标零定理及附叶推论。

形式化证明不是抽样：初值 771 个可行有序端点具有显式构造证书，任意较大参数由强归纳证明。等长蜘蛛树使用实际边的端点标号差，验证顶点和边权的精确双射。复杂度及 Python 程序等价性尚未形式化。

安装 lean-toolchain 指定的 Lean，进入根目录运行 `lake build`。
Palomar 验证需要独立的 Challenge/Solution；Challenge 内的四处故意留空是目标规格，并非实际证明依赖。实际求解模块不使用 sorry、native_decide 或额外公理。
全项目需如实披露 AI 的贡献；未声称经过完整人类专家审稿。

本仓库 Lean 软件与工具采用 MIT 许可证。引用论文和学位论文版权保持原状。
