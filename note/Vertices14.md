# Del coste espacial a un test de residuos módulo 9 y 5

## Estado

El objetivo es el rango de una cobertura de los enteros por congruencias de módulos impares, distintos dos a dos y mayores que uno. El rango es el número de primos que dividen el mínimo común múltiplo de los módulos. El teorema global sigue abierto en esta formalización.

El kernel comprueba las implicaciones

$$
\mathrm{Vertices14}\Rightarrow\mathrm{Upper14}\Rightarrow
\mathrm{Goal13}\Rightarrow\mathrm{CoversLayouts}(\mathrm{rows})
\Rightarrow \omega(Q)\ge 10.
$$

El archivo [Vertices14.lean](../Lean/Vertices14.lean) contiene la primera implicación y compone la cadena. [Direct14.lean](../Lean/Direct14.lean) da otra condición suficiente para Goal13. En ambos casos queda una afirmación universal sobre los costes. El resultado incondicional central es la desigualdad espacial [Region.bill_le_vertices](../Lean/NestedBill14.lean).

## 1. Una comparación para todo el coste marginal

Fijemos una ventana, una etapa y una regla de pesos y descuentos por celda. La regla es la misma al evaluar todos los vértices. Dentro de cada celda, una etiqueta de profundidades $i,j$ solo puede intervenir si su posición concuerda con la fila y columna en los primeros $\min(2,i)$ dígitos ternarios y $\min(1,j)$ dígitos quinarios. Para la capa $(u,v)$ se exige además $i\le u+2$ y $j\le v+1$. Esta máscara binaria es [layerMask](../Lean/Low14.lean). No requiere conocer los dígitos altos de la posición.

El cálculo procede en cuatro pasos.

1. [Rearrange14.lean](../Lean/Rearrange14.lean) compara funciones convexas crecientes de sumas de indicadores con pesos no negativos. Se retira una etiqueta de profundidad máxima. El incremento de la función al añadirla está acotado por el incremento sobre la carga máxima de las demás. En el modelo anidado todas las etiquetas anteriores están activas cuando se añade esta. La desigualdad usa solo la cota de masa de cada evento. Funciona también en empates de profundidad.
2. [Tensor14.lean](../Lean/Tensor14.lean) aplica la comparación por separado a los dos ejes del producto de supervivientes. Para un eje de base $p$, pérdida $x$ y profundidad $N$, la masa acumulada hasta el evento de profundidad $k$ es $A_k=\min(1-x,p^{-k})$. La masa de cada capa es $A_k-A_{k+1}$ si $k<N$ y $A_N$ si $k=N$. La última capa conserva toda la masa remanente. [Cell14.lean](../Lean/Cell14.lean) interpola esos productos con una distribución común sobre 140 vértices.
3. [Cone14.lean](../Lean/Cone14.lean) aplica el resultado a cualquier subconjunto fijo de etiquetas. En [Cascade14.lean](../Lean/Cascade14.lean) los términos de cada etapa son combinaciones no negativas de bisagras convexas. Aceptar una profundidad en la recursión equivale a filtrar un subconjunto fijo. La comparación se conserva al sumar las etapas y al dividir por los denominadores positivos. Así se puede evaluar la misma función marginal sobre las máscaras anidadas, sin agrupar antes en 41 perfiles.
4. [NestedBill14.lean](../Lean/NestedBill14.lean) suma las celdas y las tres elecciones de umbral. Si $B$ es la factura marginal de la ventana y $B_k$ el coste del vértice, resulta

$$
 B \le \sum_{k=0}^{139}\lambda_k B_k,
 \qquad \lambda_k\ge0,\qquad \sum_k\lambda_k=15\,3^a5^b.
$$

La reserva es exactamente la suma con los mismos coeficientes de las reservas de los vértices. La construcción de los subpesos se explica en [Geometria14.md](Geometria14.md). Una segunda derivación por cofactor y la codificación de marcas se describen en [Marcas14.md](Marcas14.md).

## 2. El margen que se necesita para subir de altura

[RowGap14.lean](../Lean/RowGap14.lean) prueba, en las unidades reales de los datos, que cada coste almacenado $C$ y reserva $D$ cumplen

$$
 C+187/10^9\le D,\qquad 25/3\le D\le3125/3,
 \qquad C\le(1-1/50000000)D.
$$

La comprobación racional independiente localiza el mínimo aditivo en la fila ordinaria $(3,187,49)$, vértice 39. Son 2 019 filas y 282 660 pares. [All14.lean](../Lean/All14.lean) reconstruye los denominadores. En las 12 filas iniciales, el testigo del denominador puede cambiar con el vértice. [First14.lean](../Lean/First14.lean) aplica el cociente a la reserva propia de la configuración. Para las otras filas [Table14.lean](../Lean/Table14.lean) identifica la reserva geométrica cuando los índices y las marcas coinciden.

Pongamos $N=3^a5^b$ y llamemos $D_*$ a la reserva de la ventana. De [Quantitative14.lean](../Lean/Quantitative14.lean) se obtiene para descuentos discretos

$$
 D_* < B+\frac{25}{12}\sum_z \mathrm{best}(z).
$$

El factor $25/12$ proviene de una cota estricta de $13/25$ sobre la compensación de las tres elecciones. Si se obtiene $B\le(1-1/50000000)D_*$ y $D_*\ge100N$, dividir por los $675N$ puntos da un margen medio estrictamente superior a $1/703125000$. La cota de reserva es automática en las dos ramas de [Upper14.lean](../Lean/Upper14.lean). La desigualdad sobre $B$ es el paso pendiente.

[Lifting14.lean](../Lean/Lifting14.lean) demuestra que al reintroducir etiquetas, la pérdida del margen medio está acotada por el coste de la cola. [Compact14.lean](../Lean/Compact14.lean) comprueba para $H=(21,14,12,9,9,8,7,7,7)$ que

$$
 \operatorname{tailCost}(H)+1/5000000000000 < 1/703125000.
$$

Así basta verificar el margen mayor en la caja de 1 976 831 999 vectores no nulos. El test anterior usaba 33 963 209 279. Los dos son criterios suficientes para cubrir exponentes arbitrarios. El número de vectores no mide el número de disposiciones.

## 3. Obligación precisa

Para toda forma, sitio y asignación de una pareja de residuos en $\mathbb Z/9\times\mathbb Z/5$ a cada etiqueta, [Vertices14](../Lean/Vertices14.lean) pide una de dos alternativas.

- En el filtro inicial, elegir modo y dos funciones de descuentos con umbral central. En cada vértice, el coste por unidad de reserva propia debe quedar bajo el cociente almacenado.
- En una rama condicionada, elegir una etapa, una fila válida y coincidente, y dos funciones de descuentos. El coste de cada vértice debe ser como máximo el numerador normalizado de la fila.

[Hard14.lean](../Lean/Hard14.lean) certifica que las 1 903 claves condicionadas son distintas. [Choose14.lean](../Lean/Choose14.lean) selecciona una entrada con las marcas correctas dada una clave de esa lista y una posición de 49. Esto no demuestra que toda asignación que no pase el filtro inicial se reduzca a una de esas claves, ni que los numeradores dominen los costes. Para validar el cálculo externo faltan, en particular, la justificación de las reducciones por simetría y de las cotas obtenidas al agrupar y maximizar los perfiles.

[Direct14.lean](../Lean/Direct14.lean) permite prescindir de los numeradores almacenados si una sola etapa y regla dan reserva al menos $20/3$ y coste a lo sumo $49999999/50000000$ veces la reserva en cada vértice. Para una configuración fija, [Fifty14.lean](../Lean/Fifty14.lean) prueba que cada coste exacto cumple $g(c,t)=g(c,0)+g(0,t)-g(0,0)$ para cada fila. Por eso bastan $5(4+7-1)=50$ valores para reconstruir los 140. El mismo argumento localiza el mínimo de la diferencia entre reserva escalada y coste. La propiedad se usa antes de maximizar o redondear.

Los registros [Vertices14.log](../logs/Vertices14.log) y [Direct14.log](../logs/Direct14.log) muestran los tipos completos de los teoremas finales. Una auditoría de axiomas estándar no elimina un argumento explícito de tipo proposición.
