# Auditoría aritmética de las claves primarias

El comprobador [primary16.py](../exact/primary16.py) estudia las desigualdades de [Primary15.lean](../Lean/Primary15.lean) con $U=12$, $V=9$. Para cada caso usa una regla común a los 140 vértices residuales. La ejecución es externa a Lean. La revisión formal de las cotas numéricas requiere todavía certificar estos cálculos en el kernel.

## Dominio y simetrías

El orden de las seis formas es el de `cases` en [soporte.py](../exact/soporte.py). Cada clave consta de una forma, el código $j$ de las cuatro marcas de 7 y el código $v$ del vértice inicial. El comprobador recorre los $6\cdot280\cdot140=235\,200$ elementos. Para cada forma, genera permutaciones de filas que conservan la rama y permutaciones de columnas que conservan el conjunto de celdas activas. Comprueba las permutaciones inducidas sobre los bloques, las incidencias de las cuatro marcas y los datos horizontal y vertical. El representante es el mínimo lexicográfico del par $(j,v)$ bajo esa acción. Se comprueba en cada caso que una misma permutación realiza las dos imágenes.

| Forma | Claves | Representantes |
|---|---:|---:|
| 0 | 39 200 | 3 278 |
| 1 | 39 200 | 9 020 |
| 2 | 39 200 | 2 980 |
| 3 | 39 200 | 8 200 |
| 4 | 39 200 | 9 020 |
| 5 | 39 200 | 8 200 |

## Primer filtro

La regla inicial asigna peso uno al parámetro central. Se intenta primero sin descuento y, cuando es necesario, con el descuento de las marcas de 7. Las marcas de 49 no intervienen en este filtro.

Antes de elegir $v$, se calcula para cada vértice extremo la suma de las cotas gruesas de Jensen. Para una celda y una capa fijas, la masa horizontal y la vertical son afines en los parámetros de esa capa en la región sin cortes. Las eliminaciones horizontales son a lo sumo $3/6$ y las verticales a lo sumo $10/20$. El vértice condicionado tiene distribución producto de las tres mezclas

$$
(2\delta_{v_1}+\delta_{k_1})/3,\qquad
(4\delta_{v_2}+\delta_{k_2})/5,\qquad
(4\delta_{v_3}+\delta_{k_3})/5 .
$$

Sus 140 pesos enteros suman 75. Las masas de capa y las reservas condicionadas se reconstruyen con esos pesos divididos por 75. Un máximo de formas lineales en las masas de capa es convexo, por lo que el promedio de las cotas gruesas domina la cota gruesa de cada vértice condicionado. Los errores de cola son constantes para la regla. Se evita interpolar el mínimo entre la cota gruesa y la refinada, pues el mínimo de dos funciones convexas puede perder la convexidad.

## Evaluación directa

Para los representantes residuales, primero se fija $v$ y después se calculan las dos cotas espaciales. [coarse16.cpp](../exact/coarse16.cpp) agrupa las 41 tarifas por capa para evaluar la cota gruesa en la región sin cortes. [multirow12.cpp](../exact/multirow12.cpp) calcula la cota refinada cuando la primera no basta. Cada mínimo corresponde al mismo código de cofactor. Si una cota gruesa ya es menor o igual al mejor mínimo encontrado, los refinamientos restantes de esa tarifa se pueden omitir. Si el presupuesto ya alcanza, se omiten también los refinamientos posteriores de ese vértice.

Se usan [los precios redondeados](../exact/verified_prices.py) contrastados por [profiles15.py](../exact/profiles15.py). Un máximo de incrementos de una sola celda se suma a la suma base. Para dos incrementos, la opción con ambas marcas en la misma celda se evalúa directamente. En las opciones con celdas distintas, cada coste base que se resta en una diferencia se cancela una sola vez. Por tanto el redondeo hacia arriba de los valores puntuales da una cota superior. Si el algoritmo permite además dos incrementos separados en la misma celda, esa opción adicional solo puede aumentar el máximo calculado.

La cola se paga con la suma de las pendientes antes de aplicar los descuentos y los pesos, que pertenecen al intervalo $[0,1]$. El cálculo con enteros usa escala $10^9$ para el coste y $120\,000$ para los fondos. Se comprueba que los fondos enteros son al menos 800 000 y que

$$
\left\lceil\frac{120\,000\,A}{B}\right\rceil\le999\,999\,980,
$$

donde $A$ es el coste entero y $B$ son los fondos enteros. Así se conserva exactamente el margen relativo $49\,999\,999/50\,000\,000$.

## Casos secundarios

[secondary16.py](../exact/secondary16.py) trata las claves de la forma 2, vértice inicial 47 y códigos de 7 iguales a 11, 151 y 207. Por cada clave construye una matriz de $16\times16\times280$ elecciones de los cortes y de las marcas de 49. Una regla que ignora un corte se extiende a todos sus valores. Una regla que usa un descuento de 49 específico solo se aplica al código correspondiente.

Si $M$ es un máximo de la segunda tarifa de 7 y $a_\ell$ la cota de esa tarifa en el código observado, la combinación $M-6(M-a_\ell)/7$ conserva $6/7$ de ese código y $1/7$ del máximo. El crédito se redondea hacia abajo. Como ambas ponderaciones finales son positivas, basta que $M$ y $a_\ell$ sean cotas superiores. En cada entrada se minimiza entre reglas después de maximizar sobre los 140 vértices, lo que impide usar una regla distinta para cada vértice.
